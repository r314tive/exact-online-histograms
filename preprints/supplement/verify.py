"""Reproduce the finite computations using a clean Python installation."""
from pathlib import Path
import hashlib
import subprocess
import sys

if not __debug__ or sys.version_info < (3, 11):
    raise SystemExit("Use Python >=3.11 with assertions enabled")
root = Path(__file__).resolve().parent
lines = (root/"SHA256SUMS").read_text(encoding="utf-8").splitlines()
for line in lines:
    digest, name = line.split("  ", 1)
    item = root/name
    item.resolve().relative_to(root)
    if item.is_symlink() or hashlib.sha256(item.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Digest mismatch for {name}")
print("PASS", len(lines), "supplement digests", flush=True)
for part in ("part1", "part2", "binary", "clock"):
    print("Checking", part, flush=True)
    subprocess.run([sys.executable, "-IBS", "verify.py"], cwd=root/part, check=True)
for name in ("tables", "twostep", "limit", "example", "states"):
    print("Cross-checking", name, flush=True)
    subprocess.run([sys.executable, "-IBS", "checks/"+name+".py"], cwd=root, check=True)
print("PASS both papers and all four suites")

