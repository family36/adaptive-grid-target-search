"""Check all files in a pristine distribution, including dotfiles."""
import hashlib
from pathlib import Path
import re
import stat

ROOT = Path(__file__).resolve().parent


def check_path(p):
    info = p.lstat()
    if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
        raise SystemExit(f"Link or reparse point: {p}")
    if stat.S_ISDIR(info.st_mode):
        return True
    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
        raise SystemExit(f"Expected an ordinary file: {p}")
    return False


def inventory(folder):
    for item in folder.iterdir():
        if check_path(item):
            yield from inventory(item)
        else:
            yield item.relative_to(ROOT).as_posix()


def main():
    found = set(inventory(ROOT))
    if "SHA256SUMS" not in found:
        raise SystemExit("Missing SHA256SUMS")
    found.remove("SHA256SUMS")
    expected = {}
    unique = set()
    for line in (ROOT / "SHA256SUMS").read_bytes().decode("ascii").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)", line)
        if not m:
            raise SystemExit(f"Malformed digest line: {line!r}")
        digest, name = m.groups()
        if (any(p in ("", ".", "..") for p in name.split("/"))
                or name.casefold() in unique or name.casefold() == "sha256sums"):
            raise SystemExit(f"Invalid or duplicate name: {name}")
        unique.add(name.casefold())
        expected[name] = digest
    if not expected or found != set(expected):
        raise SystemExit(f"Missing: {sorted(expected.keys() - found)}\n"
                         f"Extra: {sorted(found - expected.keys())}")
    for name, digest in expected.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Changed: {name}")
    print(f"Verified all {len(found)} files listed in SHA256SUMS. No extra files.")


if __name__ == "__main__":
    main()
