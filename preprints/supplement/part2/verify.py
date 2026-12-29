"""Replay both witness checkers and finite analytic tests using the standard library."""
from pathlib import Path
import hashlib
import subprocess
import sys

root = Path(__file__).resolve().parent
def check(manifest):
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        file = (manifest.parent / name).resolve()
        file.relative_to(root)
        if file.is_symlink() or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Hash failure {file}")
    print("Verified", manifest.relative_to(root), flush=True)

if (root / "SHA256SUMS").is_file():
    check(root / "SHA256SUMS")


def run(name, *args):
    print("\nRunning", name, *args, flush=True)
    subprocess.run([sys.executable, "-BS", name, *args], cwd=root, check=True)

for task in ("constants", "composition", "precision"):
    run("checks/" + task + ".py")
run("checks/zero.py", "10")
run("checks/zero.py", "11")
run("five/replay.py")
run("five/check11.py")
alternate = sorted(str(f.relative_to(root)) for pattern in ("zero-11-*", "sparse-11-*")
                   for f in (root / "five").glob(pattern + ".json.gz"))
if len(alternate) != 7:
    raise ValueError("Incomplete alternate set")
run("five/check11.py", *alternate)
run("five/controls.py")
print("\nPASS all rational witness checks, rejection controls and finite analytic checks")

