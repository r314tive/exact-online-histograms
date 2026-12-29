"""Compare the canonical streams emitted by the two bundled decoders.

Run with CPython 3.11 or later. Each decoder checks its own input and output.
The comparison covers these seven witnesses, not every possible decoder input.
SPDX-License-Identifier: MIT
"""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEFT = ROOT / "horizon15"
RIGHT = ROOT / "hidden-probabilities"
CASES = ("50000", "11111", "41000", "32000", "21110", "31100", "22100")


def compare_streams(left, right):
    digest = sha256()
    size = 0
    while True:
        a, b = left.read(1 << 20), right.read(1 << 20)
        if a != b:
            offset = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y),
                          min(len(a), len(b)))
            raise ValueError(f"streams differ at byte {size + offset}")
        if not a:
            return [size, digest.hexdigest()]
        size += len(a)
        digest.update(a)


def compare(case, name):
    python = [sys.executable, "-IBS"]
    c = python + ["convert/verify_fold.py", "--stdout", name]
    ef = python + ["codec/unmix.py", "--stdout", case]
    with subprocess.Popen(c, cwd=LEFT, stdout=subprocess.PIPE) as a, \
         subprocess.Popen(ef, cwd=RIGHT, stdout=subprocess.PIPE) as b:
        result = compare_streams(a.stdout, b.stdout)
        codes = a.wait(), b.wait()
        if codes != (0, 0):
            raise RuntimeError(f"{case} decoder exit codes {codes}")
        return result


def main():
    if sys.version_info < (3, 11) or len(sys.argv) != 1:
        raise SystemExit("Run python3 -IBS compare-witnesses.py with CPython 3.11 or later")
    original = json.loads((LEFT / "convert/reference.json").read_text())
    compact = json.loads((RIGHT / "codec/verified.json").read_text())
    names = {name.split("-")[1]: name for name in original}
    if set(names) != set(CASES) or len(original) != 7 or set(names) != set(compact):
        raise ValueError("unexpected set of witnesses")

    size = records = before = after = 0
    for case in CASES:
        name = names[case]
        c, ef = original[name], compact[case]
        result = compare(case, name)
        if result != c["raw"] or result != ef["raw"] or c["records"] != ef["records"]:
            raise ValueError(f"{case} inconsistent references")
        size += result[0]
        records += c["records"]
        before += c["packed"][0]
        after += ef["packed"][0]
        print("MATCH", case, c["records"], *result, flush=True)

    if (records, size, before, after) != (58_170_602, 4_179_673_922, 90_247_279, 74_624_644):
        raise ValueError("unexpected totals for this collection")
    print("PASS seven identical streams,", records, "entries,", size, "bytes")
    print("Encoded bytes in C and E–F:", before, after)


if __name__ == "__main__":
    main()
