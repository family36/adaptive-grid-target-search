"""Build the separator and cutoff proofs with a verified Lean dependency tree."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from threading import Lock
from time import monotonic

ROOT = Path(__file__).resolve().parent
DIRECT = "LeanPool.PlanarSeparator.PlanarSeparator.Separator"
FLAGS = ["-j4", "-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false",
         "-DmaxSynthPendingDepth=3", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = {"Cutoff.cutoff": "Cutoff.CutoffClaim", "Cutoff.corollaryM": "Cutoff.MClaim"}
IMPORT = re.compile(r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)[ \t]*$", re.M)
REPORT = re.compile(r"'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
BANNED = re.compile(r"\b(?:sorry|sorryAx|admit|axioms?|unsafe|native_decide|ofReduceBool|ofReduceNat)\b")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def manifest():
    reference = ROOT / "reference.json"
    ref = json.loads(reference.read_bytes())
    locked = {ROOT / name: value for name, value in ref["inputs_sha256"].items()}
    paths = {p for p in ROOT.rglob("*") if p.is_file() and p != reference}
    require(locked.keys() == paths, f"Unexpected or missing files: {locked.keys() ^ paths}")
    for p in paths:
        require(p.resolve(strict=True) == p and digest(p) == locked[p], f"Changed file: {p}")
    return digest(reference), locked, ref


def pool_graph(locked):
    src = ROOT / "pool/src"
    data = json.loads((ROOT / "pool/sources.json").read_bytes())
    graph = data["imports"]
    require(data["entry"] == DIRECT and len(graph) == 14 and closure(graph, DIRECT) == graph.keys(),
            "Wrong separator closure")
    require({src / p: v for p, v in data["sha256"].items()} ==
            {p: v for p, v in locked.items() if p.is_relative_to(src)}, "Pool hashes differ")
    for mod, deps in graph.items():
        path = src / Path(*mod.split(".")).with_suffix(".lean")
        require(IMPORT.findall(source(path)) == deps and
                all(dep in graph or dep.startswith("Mathlib.") for dep in deps),
                f"Wrong imports for {mod}")
    pins = json.loads((ROOT / "lake-manifest.upstream.json").read_bytes())["packages"]
    upstream = json.loads((src / "lake-manifest.json").read_bytes())["packages"]
    pool = {p["name"]: p for p in upstream}
    pool.pop("TauCeti")  # Not imported by any module in this closure.
    require(pool == {p["name"]: p for p in pins} and
            (src / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
            "Pool and project dependencies disagree")
    return {mod: set(deps) & graph.keys() for mod, deps in graph.items()}


def lean_code(text):
    """Discard nested comments and strings without changing line numbers."""
    parts, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            parts.append(" ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                parts.append("\n")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            i += 1
            parts.append(" ")
            while i < len(text) and text[i] != '"':
                if text[i] == "\n":
                    parts.append("\n")
                i += 2 if text[i] == "\\" else 1
            require(i < len(text), "Unterminated string")
            i += 1
        else:
            parts.append(text[i])
            i += 1
    require(not depth, "Unterminated comment")
    return "".join(parts)


def source(path):
    code = lean_code(path.read_text(encoding="utf-8-sig"))
    hit = BANNED.search(re.sub(r"#print\s+axioms\b", "", code))
    if hit:
        raise ValueError(f"{path}: disallowed token {hit.group()}")
    return code


def closure(graph, entry):
    reached = set()
    todo = [entry]
    while todo:
        name = todo.pop()
        if name not in reached:
            reached.add(name)
            todo.extend(dep for dep in graph[name] if dep in graph)
    return reached


def project(locked):
    paths = [ROOT / "Check.lean", *sorted(ROOT.glob("Cut*.lean")),
             *sorted((ROOT / "R0067").glob("*.lean"))]
    graph, files = {}, {}
    for path in paths:
        require(path in locked, f"Missing SHA256SUMS entry: {path}")
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        files[name] = path
        graph[name] = {dep for dep in IMPORT.findall(source(path))
                       if dep.startswith(("Cut", "R0067.")) or dep == "Check"}
    missing = set().union(*graph.values()) - files.keys()
    require(not missing, f"Missing project sources: {missing}")
    reached = closure(graph, "Check")
    require(reached == files.keys(), f"Not imported by Check: {files.keys() - reached}")
    return graph, files


def check_plan(code):
    """Require one qualified #check / #print axioms pair per declaration."""
    plan, names = {}, []
    for number, line in enumerate(code.splitlines(), 1):
        cmd = line.strip()
        if not re.match(r"#(?:check\b|print\s+axioms\b)", cmd):
            continue
        is_type = len(plan) % 2 == 0
        prefix = r"#check\s+@" if is_type else r"#print\s+axioms\s+"
        match = re.fullmatch(prefix + r"([\w']+(?:\.[\w']+)+)", cmd)
        require(match, f"Malformed or out-of-order Check.lean:{number}: {cmd}")
        name = match[1]
        if is_type:
            require(name not in names, f"Repeated check: {name}")
            names.append(name)
        else:
            require(name == names[-1], f"Expected axioms for {names[-1]}, found {name}")
        plan[number] = is_type, name
    require(len(plan) == 2 * len(names), "Missing #print axioms")
    require(MAIN.keys() <= set(names), f"Missing checks: {MAIN.keys() - set(names)}")
    return plan


def check_report(report):
    if report[2] is not None:
        values = [item.strip() for item in report[2].split(",")]
        require(set(values) <= ALLOWED and len(values) == len(set(values)),
                f"Unexpected axioms for {report[1]}: {values}")


def check_output(plan, output, expected):
    shown = []
    for raw in output.splitlines():
        msg = json.loads(raw)
        data, line = msg["data"], msg["pos"]["line"]
        require(msg["severity"] == "information", f"Unexpected diagnostic: {data}")
        shown.append((line, data))
        if line not in plan:
            require(not REPORT.search(data), f"Extra axiom report on line {line}")
            continue
        is_type, name = plan[line]
        if is_type:
            match = re.fullmatch(r"@?" + re.escape(name) + r"\s*:\s*(\S.*)", data, re.S)
            require(match, f"Expected #check @{name}, got {data}")
            if name in MAIN:
                require(match[1] == MAIN[name], f"Wrong final type: {data}")
        else:
            report = REPORT.fullmatch(data)
            require(report and report[1] == name, f"Expected axioms for {name}, got {data}")
            check_report(report)
    require(len(shown) == 226 and [line for line, _ in shown[6:]] == list(plan),
            "Expected six definitions followed by 110 type and axiom pairs")
    displayed = "".join(f"-- Check.lean:{line}\n{value}\n" for line, value in shown)
    actual = sha256(displayed.encode()).hexdigest()
    require(actual == expected, f"Check.lean output differs: {actual}")
    return displayed


def dependency_paths(code, output, local, pool, packages, stdlib):
    """Match the complete --deps output, in order, including both implicit Init imports."""
    actual = [Path(s).resolve(strict=True) for s in output.splitlines()]
    expected = []
    for dep in ("Init", "Init", *IMPORT.findall(code)):
        obj = Path(*dep.split(".")).with_suffix(".olean")
        if dep.startswith(("Cut", "R0067.")):
            base = local
        elif dep.startswith("LeanPool."):
            base = pool
        elif dep.split(".")[0] in {"Lean", "Init", "Std", "Lake"}:
            base = stdlib
        else:
            matches = [pkg for pkg in packages if (pkg / obj).is_file()]
            require(len(matches) == 1, f"Missing or ambiguous package module {dep}: {matches}")
            base = matches[0]
        path = (base / obj).resolve(strict=True)
        require(path == base / obj and path.is_file(), f"Unexpected import target {path}")
        expected.append(path)
    require(actual == expected, f"Import mismatch: {actual}, expected {expected}")
    return actual


def schedule(graph, compile_one, jobs):
    order = TopologicalSorter(graph)
    order.prepare()
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        pending = []
        while order.is_active():
            pending.extend(sorted(order.get_ready()))
            while pending and len(running) < jobs:
                name = pending.pop(0)
                running[executor.submit(compile_one, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                order.done(running.pop(task))


def stamp():
    return datetime.now().astimezone().isoformat(timespec="milliseconds")


def rebuild(packages_dir, build, jobs, log, fetch):
    lock = Lock()

    def emit(message):
        with lock:
            print(message, file=log, flush=True)

    key, locked, ref = manifest()
    emit(f"Verified reference.json {key}, entries={len(locked)}")
    graph, files = project(locked)
    plan = check_plan(source(files["Check"]))
    require(len(graph) == 51 and len(plan) == 220, "Wrong project or check count")
    modules = pool_graph(locked)
    out, pool, home = [build / n for n in ("local", "pool", "home")]
    for directory in (out, pool, home):
        directory.mkdir()
    launcher = shutil.which("lean")
    require(launcher, "Put the Lean 4.36.0 bin directory first on PATH")
    lean = Path(launcher).resolve(strict=True)
    stdlib = lean.parent.parent / "lib/lean"
    packages = [packages_dir / d["name"] / ".lake/build/lib/lean"
                for d in fetch.pins() if d["name"] != "Cli"]
    require(all(p.is_dir() and p.resolve() == p for p in packages), "Missing library or link")
    for path in (ROOT, packages_dir, build, lean):
        require(not any(c in str(path) for c in (os.pathsep, "\n", "\r", "\t")),
                f"Unsupported separator in path: {path}")
    env = fetch.environment()
    env.update(LEAN_NUM_THREADS="2", HOME=str(home), USERPROFILE=str(home),
               XDG_CACHE_HOME=str(home / "cache"),
               LEAN_PATH=os.pathsep.join(map(str, [out, pool, *packages])))
    pool_env = dict(env, LEAN_PATH=os.pathsep.join(map(str, [pool, *packages])))
    emit(f"Python={sys.executable} {sys.version}\nLean={lean} sha256={digest(lean)}"
         f"\nLEAN_PATH={env['LEAN_PATH']}\nPool LEAN_PATH={pool_env['LEAN_PATH']}"
         f"\nstdlib={stdlib}\nLEAN_NUM_THREADS=2 jobs={jobs}")

    def run(*args, environment=env):
        cmd = subprocess.list2cmdline(list(map(str, args)))
        start = monotonic()
        emit(f"{stamp()} start {cmd}")
        proc = subprocess.run(args, cwd=ROOT, env=environment, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        output = proc.stdout.decode("utf-8").replace("\r\n", "\n")
        emit(f"{stamp()} finish {cmd}\n{output}exit={proc.returncode} elapsed={monotonic()-start:.3f}s")
        require(proc.returncode == 0 and "declaration uses 'sorry'" not in output
                and "sorryAx" not in output and "PANIC" not in output, f"Failed: {cmd}")
        return output

    version = run(lean, "--version")
    require(version.startswith("Lean (version 4.36.0,") and run(lean, "--githash").strip()
            == fetch.LEAN_REV, "Unexpected Lean")
    require(Path(run(lean, "--print-prefix").strip()).resolve() == lean.parent.parent,
            "Unexpected Lean installation")
    hashes = {}

    def record(obj):
        require(obj.stat().st_size, f"Empty artifact: {obj}")
        value = digest(obj)
        with lock:
            if obj not in hashes:
                hashes[obj] = value
                print(f"olean sha256 {value}  {obj}", file=log, flush=True)
            require(hashes[obj] == value, f"Artifact changed: {obj}")

    def probe(path, environment=env):
        code = source(path)
        output = run(lean, "--deps", path.relative_to(ROOT), environment=environment)
        for obj in dependency_paths(code, output, out, pool, packages, stdlib):
            record(obj)

    def compile_pool(name):
        rel = Path(*name.split("."))
        path = ROOT / "pool/src" / rel.with_suffix(".lean")
        probe(path, pool_env)
        obj = pool / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        require(not obj.exists(), f"Existing artifact: {obj}")
        run(lean, *FLAGS, "-R", "pool/src", "-o", obj, path.relative_to(ROOT), environment=pool_env)
        record(obj)

    schedule(modules, compile_pool, 1)
    require(set(pool.rglob("*.olean")) ==
            {pool / Path(*m.split(".")).with_suffix(".olean") for m in modules},
            "Unexpected Lean Pool artifact set")
    sep = ROOT / "pool/CheckSeparator.lean"
    probe(sep, pool_env)
    output = run(lean, *FLAGS, sep.relative_to(ROOT), environment=pool_env)
    reports = list(REPORT.finditer(output))
    require(len(reports) == 3 and [r[1] for r in reports] ==
            re.findall(r"^#print axioms ([\w.]+)$", source(sep), re.M), "Missing separator reports")
    for report in reports:
        check_report(report)
    require(sha256(output.encode()).hexdigest() == ref["separator_sha256"],
            "Separator output differs")
    print("Separator checked. Building 51 local modules.", flush=True)

    def compile_one(name):
        path = files[name]
        require(digest(path) == locked[path], f"Source changed: {path}")
        probe(path)
        rel = path.relative_to(ROOT)
        obj = (out / rel).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        require(not obj.exists(), f"Existing artifact: {obj}")
        # An open namespace can shorten Classical.choice in a module's own report.
        opts = ["--json"] if name == "Check" else []
        output = run(lean, "-j2", "-Dpp.fullNames=true", *opts, "-o", obj, rel)
        if name == "Check":
            displayed = check_output(plan, output, ref["declarations_sha256"])
            (build / "declarations.txt").write_bytes(displayed.encode())
        else:
            for report in REPORT.finditer(output):
                check_report(report)
        record(obj)

    schedule(graph, compile_one, jobs)
    require(set(out.rglob("*.olean")) ==
            {(out / p.relative_to(ROOT)).with_suffix(".olean") for p in files.values()},
            "Unexpected project artifact set")
    for obj, value in hashes.items():
        require(digest(obj) == value, f"Artifact changed: {obj}")
    roots = {"local": out, "pool": pool, "stdlib": stdlib,
             **{path.parents[3].name: path for path in packages}}
    objects = {}
    for obj, value in hashes.items():
        matches = [f"{key}/{obj.relative_to(base).as_posix()}" for key, base in roots.items()
                   if obj.is_relative_to(base)]
        require(len(matches) == 1, f"Ambiguous object: {obj}")
        objects[matches[0]] = value
    names = "\n".join(sorted(objects))
    require(len(objects) == 108 and sha256(names.encode()).hexdigest() == ref["objects_sha256"],
            "Expected the original 108 objects and their library origins")
    (build / "olean.json").write_text(json.dumps(objects, sort_keys=True, indent=2) + "\n",
                                     encoding="utf8")
    require(manifest() == (key, locked, ref), "Build inputs changed")
    require(project(locked) == (graph, files), "Project source set changed")
    emit("Rechecked 108 olean hashes and all build inputs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path, help="packages directory created by fetch.py")
    parser.add_argument("out", type=Path, help="new output directory outside the distribution")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    args = parser.parse_args()
    packages = args.packages.resolve(strict=True)
    build = args.out.resolve()
    for path in (packages.parent, build):
        require(not path.is_relative_to(ROOT.parent), "Keep dependencies and builds outside the archive")
    require(not build.is_relative_to(packages.parent) and not os.path.lexists(args.out),
            "Choose a new output directory outside the dependencies")
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(ROOT))
    import fetch
    require(Path(fetch.__file__).resolve() == ROOT / "fetch.py", "Wrong dependency checker")
    start = monotonic()
    build.mkdir(parents=True)
    logfile = build / "build.log"
    print("Log:", logfile, flush=True)
    with logfile.open("x", encoding="utf-8", newline="\n") as log:
        print(f"{stamp()} cwd={ROOT}\n{sys.executable} -IB {subprocess.list2cmdline(sys.argv)}",
              file=log, flush=True)
        try:
            snapshot = digest(packages.parent / "libraries.json")
            fetch.verify(packages)
            rebuild(packages, build, args.jobs, log, fetch)
            fetch.verify(packages)
            require(digest(packages.parent / "libraries.json") == snapshot,
                    "Dependency inventory changed")
        except BaseException as error:
            print(f"{stamp()} FAIL elapsed={monotonic()-start:.3f}s {error!r}", file=log)
            raise
        result = ("PASS: 14 separator + 51 local modules, 6 definitions, "
                  "110 type and axiom pairs, 108 object files")
        print(f"{stamp()} {result} elapsed={monotonic()-start:.3f}s", file=log)
    print(result)


if __name__ == "__main__":
    main()
