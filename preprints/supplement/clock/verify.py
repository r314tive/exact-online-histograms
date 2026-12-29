"""Verify the widths, preparation probabilities and portable protocols in Paper B."""
import subprocess
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
if not __debug__ or sys.version_info < (3, 11):
    raise SystemExit("Use Python 3.11 or later with assertions enabled")
for name, expected in (
        ("half_check", "PASS K 9 low"),
        ("quantitative", "PASS arithmetic K 3..512"),
        ("excess_check", "PASS all 998"),
        ("prepare", "PASS preparation K 8"),
        ("finite", "PASS exact machine K 5"),
        ("roundtrip", "PASS challenge K 5"),
        ("general", "PASS general K 9")):
    print("Checking", name, flush=True)
    res = subprocess.run([sys.executable, "-IBS", name+".py"], cwd=root,
                         text=True, stdout=subprocess.PIPE)
    print(res.stdout, end="", flush=True)
    if res.returncode or expected not in res.stdout:
        raise RuntimeError(f"Incomplete check {name}, exit {res.returncode}")
print("PASS state cost and advance preparation checks")

