"""Fetch pinned public Lean dependencies into an empty directory or verify them."""
# Adapted from family36/online-snake-lower-bound v1.0.0.
# Copyright (c) 2026 Keita Yamamoto. MIT License, see ../LICENSE.
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys

HERE = Path(__file__).resolve().parent
UPSTREAM = HERE / "lake-manifest.upstream.json"
LOCK = json.loads((HERE / "dependencies.json").read_bytes())
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def checked(path, expected, *, crlf=False):
    data = path.read_bytes()
    # The lock records the external configuration files and licenses from
    # a CRLF checkout. Git blob checks always use the original, raw bytes.
    recorded = data.replace(b"\n", b"\r\n") if crlf else data
    check(hashlib.sha256(recorded).hexdigest() == expected, f"SHA-256 mismatch: {path}")
    return data


def pins():
    data = checked(UPSTREAM, LOCK["manifest_sha256"])
    entries = json.loads(data)["packages"]
    deps = LOCK["packages"]
    check(len(entries) == len(deps) == len({d["name"] for d in deps}) == 9, "package count")
    for d, p in zip(deps, entries):
        check((d["name"], d["url"], d["revision"], d["config"]) ==
              (p["name"], p["url"], p["rev"], p["configFile"]), f"wrong pin: {d}")
        check(d["name"].isidentifier() and re.fullmatch(r"[a-f0-9]{40}", d["revision"])
              and re.fullmatch(r"https://github\.com/[\w-]+/[\w-]+", d["url"]), "invalid pin")
    check((HERE / "lean-toolchain").read_text().strip() == LOCK["toolchain"]
          == "leanprover/lean4:v4.36.0", "toolchain mismatch")
    return deps


def environment():
    # Do not inherit overrides of Git, Lean, Lake or the Mathlib cache endpoint.
    keys = {"PATH", "PATHEXT", "SYSTEMROOT", "WINDIR", "COMSPEC", "TEMP", "TMP",
            "TMPDIR", "LANG", "LC_ALL", "NUMBER_OF_PROCESSORS", "PROCESSOR_ARCHITECTURE"}
    env = {k: v for k, v in os.environ.items() if k.upper() in keys}
    env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
               GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0")
    return env


def git(root, *args):
    cmd = ["git", "-c", "credential.helper=", "-c", "core.autocrlf=false",
           "-c", "core.symlinks=false", "-c", "core.longpaths=true"]
    if os.name == "nt":
        cmd += ["-c", "http.sslBackend=schannel"]
    return subprocess.check_output([*cmd, *args], cwd=root, env=environment())


def ordinary(path):
    s = path.lstat()
    check(not stat.S_ISLNK(s.st_mode)
          and not getattr(s, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT,
          f"link or reparse point: {path}")
    check(stat.S_ISREG(s.st_mode) or stat.S_ISDIR(s.st_mode), f"special file: {path}")
    return stat.S_ISDIR(s.st_mode)


def sources(root, directory):
    for path in directory.iterdir():
        folder = ordinary(path)
        if directory == root and path.name in (".git", ".lake"):
            check(folder, f"expected directory: {path}")
        elif folder:
            yield from sources(root, path)
        else:
            yield path


def verify_sources(packages):
    deps = pins()
    check(ordinary(packages) and {p.name for p in packages.iterdir()} ==
          {d["name"] for d in deps}, f"unexpected package list: {packages}")
    for d in deps:
        root = packages / d["name"]
        check(ordinary(root) and ordinary(root / ".git"), f"missing checkout: {root}")
        rev = git(root, "rev-parse", "HEAD").decode().strip()
        check(rev == d["revision"], f"HEAD differs: {root}")
        # Compare the working bytes directly with the pinned tree, independent
        # of the index, ignore rules, clean filters or filesystem timestamps.
        blobs = {}
        for record in git(root, "ls-tree", "-rz", rev).split(b"\0")[:-1]:
            info, name = record.split(b"\t", 1)
            mode, kind, oid = info.split()
            check(kind == b"blob", f"unsupported Git entry: {record}")
            blobs[name.decode()] = oid.decode()
        count = len(blobs)
        for path in sources(root, root):
            data = path.read_bytes()
            oid = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            check(blobs.pop(path.relative_to(root).as_posix(), None) == oid,
                  f"changed or extra file: {path}")
        if blobs:
            raise ValueError(f"missing file: {root / next(iter(blobs))}")
        checked(root / d["config"], d["config_sha256"], crlf=True)
        checked(root / "LICENSE", d["license_sha256"], crlf=True)
        print(d["name"], rev, count, "files verified", flush=True)
    mathlib = packages / "mathlib"
    data = checked(mathlib / "lake-manifest.json", LOCK["mathlib_manifest_sha256"], crlf=True)
    transitive = json.loads(data)["packages"]
    check([(p["name"], p["url"], p["rev"]) for p in transitive] ==
          [(d["name"], d["url"], d["revision"]) for d in deps if d["name"] != "mathlib"],
          "Mathlib dependencies differ")
    check((mathlib / "lean-toolchain").read_text().strip() == LOCK["toolchain"],
          "Mathlib toolchain differs")


def modules():
    # Direct imports of the two libraries. Only public dependency names
    # reach the cache tool, which computes their transitive closure locally.
    roots = set()
    graph = json.loads((HERE / "pool/sources.json").read_bytes())["imports"]
    seen = set()

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        if module.startswith("Mathlib."):
            roots.add(module)
        elif module in graph:
            for child in graph[module]:
                visit(child)

    visit("LeanPool.PlanarSeparator.PlanarSeparator.Separator")
    for src in [*HERE.glob("*.lean"), *(HERE / "R0067").glob("*.lean")]:
        for name in re.findall(r"^import (Mathlib\.[\w.]+)", src.read_text("utf8"), re.M):
            roots.add(name)
    check(len(roots) == 42, f"unexpected Mathlib imports: {len(roots)}")
    return sorted(roots)


def probe(packages, lean, env):
    libraries = [packages / d["name"] / ".lake/build/lib/lean"
                 for d in pins() if d["name"] != "Cli"]
    for lib in libraries:
        check(lib.is_dir(), f"missing library: {lib}")
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str, libraries)))
    imports = "".join(f"import {m}\n" for m in modules())
    subprocess.run([lean, "--stdin"], input=imports.encode(), env=env,
                   cwd=packages.parent, check=True)


def cache_inventory(packages):
    files = {}
    for d in pins():
        root = packages / d["name"] / ".lake/build/lib/lean"
        if not root.exists():
            continue
        for parent in (root.parents[2], root.parents[1], root.parent, root):
            check(ordinary(parent), f"expected directory: {parent}")
        for path in sources(packages, root):
            files[path.relative_to(packages).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    return files


def verify(packages: Path) -> None:
    """Check sources, then the local snapshot of the downloaded Lean libraries."""
    verify_sources(packages)
    before = json.loads((packages.parent / "libraries.json").read_bytes())
    check(before and before == cache_inventory(packages), "Lean library inventory differs")
    print(len(before), "library files unchanged since fetch", flush=True)


def fetch(dest):
    check(not dest.is_relative_to(HERE.parent), "put dependencies outside the distribution")
    dest.mkdir(parents=True)
    env = environment()
    home = dest / "home"
    home.mkdir()
    env.update(HOME=str(home), USERPROFILE=str(home), CURL_HOME=str(home),
               LAKE_HOME=str(home / "lake"), XDG_CACHE_HOME=str(home / "cache"),
               MATHLIB_CACHE_DIR=str(dest / "cache"), MATHLIB_NO_CACHE_ON_UPDATE="1")
    lean = Path(shutil.which("lean") or "").resolve(strict=True)
    lake = Path(shutil.which("lake") or "").resolve(strict=True)
    print("lean", lean, "lake", lake, flush=True)
    check(lean.parent == lake.parent and lean.is_file() and lake.is_file(), "check PATH")
    check(subprocess.check_output([lean, "--githash"], cwd=dest, env=env).decode().strip()
          == LEAN_REV, "wrong Lean revision")
    for exe in (lean, lake, "git", "curl"):
        subprocess.run([exe, "--version"], cwd=dest, env=env, check=True)
    deps = pins()
    shutil.copyfile(HERE / "lean-toolchain", dest / "lean-toolchain")
    shutil.copyfile(UPSTREAM, dest / "lake-manifest.json")
    (dest / "lakefile.toml").write_text(
        'name = "formal"\n[[require]]\nname = "mathlib"\n'
        'git = "https://github.com/leanprover-community/mathlib4"\nrev = "v4.36.0"\n',
        encoding="utf8")
    staging = dest / ".lake/packages"
    staging.mkdir(parents=True)
    for d in deps:
        print("Fetching", d["url"], d["revision"], flush=True)
        root = staging / d["name"]
        root.mkdir()
        git(root, "init", "-q")
        # Lake invokes Git separately. Keep its view of symlinks consistent
        # with the checkout, including the documentation link in Batteries.
        git(root, "config", "--local", "core.symlinks", "false")
        git(root, "remote", "add", "origin", d["url"])
        git(root, "fetch", "--depth=1", "--no-tags", "origin", d["revision"])
        git(root, "checkout", "-q", "--detach", d["revision"])
    verify_sources(staging)
    cmd = [lake, "--no-cache", "exe", "cache", "get", "--cache-from=master", *modules()]
    print(*cmd, flush=True)
    subprocess.run(cmd, cwd=dest, env=env, check=True)
    checked(dest / "lake-manifest.json", LOCK["manifest_sha256"])
    # The public cache uses Lake's default packages directory when unpacking.
    packages = dest / "packages"
    check(staging.resolve() == dest / ".lake/packages" and not packages.exists(),
          "unexpected staging directory")
    staging.rename(packages)
    verify_sources(packages)
    probe(packages, lean, env)
    files = cache_inventory(packages)
    with (dest / "libraries.json").open("x", encoding="utf8") as out:
        json.dump(files, out, sort_keys=True, indent=2)
    print(len(files), "library files recorded", flush=True)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--verify", action="store_true", help="check existing downloads offline")
    args = parser.parse_args()
    if args.verify:
        verify(args.dest.resolve() / "packages")
    else:
        fetch(args.dest.resolve())
