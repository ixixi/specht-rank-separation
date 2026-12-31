"""Verify a local cache of compiled dependencies shared by the two projects.

Keep the digest from a trusted build separately. No binary is fetched.
Call verify(objects, sha256) from a pinned Lean environment, or use the CLI.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

VENDOR = Path(__file__).resolve().parent
TREES = {"OAI": "oai", "Lemmata": "lemmata", "FixedPointTheorems": "fixed-point-theorems"}
MANIFEST = ".vendor-cache.json"
OPTIONS = ["-DautoImplicit=false"]


def digest(f):
    h = sha256()
    with f.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def compiled_digest(target):
    files = [target] + [target.with_suffix(ext) for ext in
                        (".olean.private", ".olean.server", ".ir", ".ir.sig")]
    if not target.is_file():
        raise FileNotFoundError(target)
    data = [(f.name, digest(f)) for f in files if f.is_file()]
    return sha256(json.dumps(data).encode()).hexdigest()


def environment():
    """Record the active compiler and pinned package revisions, independent of the paper."""
    def lean(opt):
        return subprocess.check_output(["lean", opt], text=True).strip()

    prefix = Path(lean("--print-prefix")).resolve()
    std = prefix / "lib/lean"
    compiler = [prefix / "bin/lean", *sorted(std.glob("lib*shared*.so"))]
    packages = {}
    for entry in os.environ["LEAN_PATH"].split(os.pathsep):
        folder = Path(entry).resolve()
        if not entry or folder in (std, (VENDOR.parent / ".lake/build/lib/lean").resolve()):
            continue
        if folder.parts[-4:] != (".lake", "build", "lib", "lean"):
            raise ValueError(f"Unexpected dependency directory {folder}")
        root = folder.parents[3]
        rev = (root / ".git/HEAD").read_text().strip()
        if not re.fullmatch("[0-9a-f]{40}", rev) or root.name in packages:
            raise ValueError(f"Use one detached checkout per package: {root}")
        if any((folder / lib).exists() for lib in TREES):
            raise ValueError(f"Unexpected external library in {folder}")
        packages[root.name] = rev
    if "mathlib" not in packages:
        raise ValueError("Run in the environment of the pinned mathlib checkout")
    return {"version": lean("--version"), "options": OPTIONS,
            "compiler": {p.name: digest(p) for p in compiler},
            "packages": list(map(list, packages.items()))}


def sources():
    files = {}
    for lib, subtree in TREES.items():
        root = VENDOR / subtree
        for f in sorted((root / lib).rglob("*.lean")):
            name = ".".join(f.relative_to(root).with_suffix("").parts)
            if name in files:
                raise ValueError(f"Duplicate module {name}")
            files[name] = f
    if {n.split(".")[0] for n in files} != set(TREES):
        raise ValueError("Missing external source tree")
    return files


def inspect(folder, expected):
    """Require a complete source and object match, including Lean sidecars."""
    if expected.get("format") != 1 or environment() != expected["environment"]:
        raise ValueError("Compiler, options or pinned dependencies changed")
    files = sources()
    modules = expected["modules"]
    if set(modules) != set(files):
        raise ValueError("External source set changed")
    objects = {f.relative_to(folder) for f in folder.rglob("*.olean")}
    if objects != {Path(*name.split(".")).with_suffix(".olean") for name in files}:
        raise ValueError("Missing or unexpected compiled modules")
    for name, source in files.items():
        if modules[name]["source"] != digest(source):
            raise ValueError(f"External source changed: {name}")
    checked = {}
    for name in files:
        compiled = compiled_digest(folder / Path(*name.split(".")).with_suffix(".olean"))
        if modules[name]["object"] != compiled:
            raise ValueError(f"External object or sidecar changed: {name}")
        checked[name] = compiled
    return checked


def seal(folder, identity, inputs, outputs):
    """Record a successful local build, comparing the files with its build records."""
    if inputs.keys() != outputs.keys():
        raise ValueError("Incomplete build records")
    manifest = {"format": 1, "environment": identity, "modules": {
        m: {"source": h, "object": outputs[m]} for m, h in inputs.items()}}
    inspect(folder, manifest)
    dest = folder / MANIFEST
    data = json.dumps(manifest, sort_keys=True, indent=2).encode() + b"\n"
    if dest.is_file() and dest.read_bytes() == data:
        return digest(dest)
    with dest.open("xb") as f:
        f.write(data)
    return digest(dest)


def verify(folder, expected_sha256):
    folder = Path(folder).resolve()
    data = (folder / MANIFEST).read_bytes()
    if sha256(data).hexdigest() != expected_sha256:
        raise ValueError("Wrong external cache manifest digest")
    result = inspect(folder, json.loads(data))
    print(f"Verified {len(result)} external modules. Cache SHA-256 {expected_sha256}", flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["verify"])
    parser.add_argument("objects", type=Path)
    parser.add_argument("--sha256", required=True)
    args = parser.parse_args()
    verify(args.objects, args.sha256)
