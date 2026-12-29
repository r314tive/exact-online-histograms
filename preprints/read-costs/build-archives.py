"""Recreate the seven distribution files from a checkout of this repository.

With no argument, compare SHA-256 digests in memory. An optional new
directory receives the four PDFs and three ZIPs after all checks pass.
The member list is taken from each supplement's SHA256SUMS. Extra files
such as logs, build products and installed dependencies are never included.
DEFLATE output may depend on the zlib version.
SPDX-License-Identifier: MIT
"""
from hashlib import sha256
from io import BytesIO
from pathlib import Path, PurePosixPath
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo
import re
import sys
import zlib

HERE = Path(__file__).resolve().parent
ARCHIVES = {
    "exact-online-histograms-15-lean.zip": ("horizon15", 137, 7),
    "price-of-a-state-limit-supplement.zip": ("state-limit", 37, 9),
    "private-weights-lean.zip": ("hidden-probabilities", 214, 7),
}
PDFS = {
    "optimal-reads-and-state-bounds.pdf",
    "price-of-a-state-limit.pdf",
    "private-weights.pdf",
    "hidden-intervals.pdf",
}


def inventory(raw):
    entries = {}
    for line in raw.decode("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = PurePosixPath(name)
        if (not re.fullmatch("[0-9a-f]{64}", digest) or name in entries
                or not path.parts or path.is_absolute() or ".." in path.parts
                or path.as_posix() != name or "\\" in name or ":" in name):
            raise ValueError(f"invalid inventory entry {name!r}")
        entries[name] = digest
    return entries


def load(path):
    if path.resolve() != path or not path.is_file():
        raise ValueError(f"expected a regular file at {path}")
    return path.read_bytes()


def archive(folder, count, level):
    root = HERE / folder
    manifest = load(root / "SHA256SUMS")
    entries = inventory(manifest)
    if len(entries) != count - 1 or "SHA256SUMS" in entries:
        raise ValueError(f"unexpected inventory in {folder}")
    entries["SHA256SUMS"] = sha256(manifest).hexdigest()
    data = BytesIO()
    with ZipFile(data, "w") as out:
        for name, digest in sorted(entries.items()):
            raw = load(root / name)
            if sha256(raw).hexdigest() != digest:
                raise ValueError(f"member mismatch in {folder}/{name}")
            info = ZipInfo(name, (2026, 12, 29, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            packed = name.endswith((".d15f", ".d15v3"))
            method = ZIP_STORED if packed else ZIP_DEFLATED
            out.writestr(info, raw, compress_type=method, compresslevel=level)
    return data.getvalue()


def main():
    if len(sys.argv) > 2 or sys.version_info < (3, 11):
        raise SystemExit("Use python3 -IBS build-archives.py [new-directory]")
    expected = inventory(load(HERE / "zenodo-v1.sha256"))
    if expected.keys() != PDFS | ARCHIVES.keys():
        raise ValueError("unexpected distribution inventory")
    print("zlib", zlib.ZLIB_RUNTIME_VERSION)
    files = {name: load(HERE / name) for name in sorted(PDFS)}
    for name, settings in ARCHIVES.items():
        files[name] = archive(*settings)
    for name, data in files.items():
        if sha256(data).hexdigest() != expected[name]:
            raise ValueError(f"distribution digest mismatch for {name}")
        print("MATCH", name, len(data), expected[name])
    if len(sys.argv) == 2:
        target = Path(sys.argv[1])
        target.mkdir()
        for name, data in files.items():
            with (target / name).open("xb") as f:
                f.write(data)
            if (target / name).read_bytes() != data:
                raise OSError(f"readback mismatch for {name}")
    print("PASS four PDFs and three ZIPs")


if __name__ == "__main__":
    main()
