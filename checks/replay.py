"""Check the Lean import closure and the public declaration list.

Run through `lake env python3` from the package root. Only mathlib and its
dependencies need to be built in advance. Use a new directory for each
independent replay. A failed replay can be resumed in its own directory.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
from time import monotonic

ROOTS = {
    "SpechtRankSeparation": Path("."),
    "SpechtRankExponents": Path("vendor"),
    "OAI": Path("vendor/oai"),
    "FixedPointTheorems": Path("vendor/fixed-point-theorems"),
    "Lemmata": Path("vendor/lemmata"),
}
EXTERNAL = {"OAI", "FixedPointTheorems", "Lemmata"}
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)
MAIN = "SpechtRankSeparation"
VERIFY = Path("checks/Verify.lean")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


cache_api = runpy.run_path(str(Path(__file__).resolve().parents[1] / "vendor/cache.py"))
compiled_digest = cache_api["compiled_digest"]


def check_log(log):
    text = log.read_text()
    names = re.findall(r"^#check @(\S+)", VERIFY.read_text(), re.M)
    if not names or len(names) != len(set(names)):
        raise ValueError("Missing or duplicate declarations")
    for token in ("CHECK", "BODY"):
        if re.findall(rf"^{token} (\S+)", text, re.M) != names:
            raise ValueError(f"Unexpected {token} list")
    matches = re.findall(
        r"^'(.+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)\s*$",
        text, re.M)
    if [name for name, _ in matches] != names:
        raise ValueError("Unexpected axioms list")
    for name, axioms in matches:
        if axioms and set(re.split(r",\s+", axioms)) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom at {name}")
    if re.search(r"\b(sorry|sorryAx|native_decide)\b|error:|warning:|⋯", text):
        raise ValueError(f"Check for errors, warnings or omitted proofs in {log}")
    print(f"Verified {len(names)} declarations. Log SHA-256 {digest(log)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=1, help="maximum concurrent Lean processes")
    parser.add_argument("--threads", type=int, default=2, help="Lean threads per process")
    parser.add_argument("--target", default=MAIN, help="check a single module and its prerequisites")
    parser.add_argument("--prebuilt", type=Path, help="use this checked directory for external libraries")
    parser.add_argument("--cache-sha256", help="digest saved independently when the libraries were built")
    parser.add_argument("--build-cache", action="store_true", help="build only the shared external libraries")
    parser.add_argument("--compile-only", action="store_true")
    args = parser.parse_args()
    if min(args.threads, args.jobs) < 1 or "LEAN_PATH" not in os.environ:
        parser.error("Run through lake env with positive process and thread counts")
    if bool(args.prebuilt) != bool(args.cache_sha256):
        parser.error("--prebuilt and --cache-sha256 must be supplied together")
    if args.build_cache and (args.prebuilt or args.target != MAIN):
        parser.error("--build-cache requires its own output directory and all external modules")
    folder = args.output.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    cache = folder / "replay.json"
    if not cache.exists() and any(folder.iterdir()):
        parser.error("Use an empty output directory or a previous replay directory")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    options = [f"-j{args.threads}", *cache_api["OPTIONS"]]
    identity = [version, digest(Path("lake-manifest.json")), digest(Path("lakefile.toml"))]
    records = json.loads(cache.read_text()) if cache.exists() else {}
    dirs = [str(folder)]
    prebuilt = args.prebuilt.resolve() if args.prebuilt else None
    if prebuilt:
        if any((folder / lib).exists() for lib in EXTERNAL):
            parser.error("Use a separate local output without copies of the external libraries")
        if prebuilt == folder:
            parser.error("The prebuilt directory must be separate from the output directory")
        checked = cache_api["verify"](prebuilt, args.cache_sha256)
        dirs.append(str(prebuilt))
    else:
        external_identity = cache_api["environment"]()
    if (folder / cache_api["MANIFEST"]).exists():
        parser.error("A sealed cache is read-only. Use --prebuilt or a new output directory")
    local = Path(".lake/build/lib/lean").resolve()
    paths = [p for p in os.environ["LEAN_PATH"].split(os.pathsep)
             if p and Path(p).resolve() != local]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(dirs + paths))
    logs = folder / "logs"
    logs.mkdir(exist_ok=True)
    print(version, flush=True)
    sources, targets, imports, hashes = {}, {}, {}, {}
    done = set()
    source_hashes = {}

    def visit(name):
        if name in hashes:
            return
        lib = name.split(".")[0]
        rel = Path(name.replace(".", "/"))
        src = ROOTS[lib] / rel.with_suffix(".lean")
        sources[name] = src
        deps = [d for d in IMPORT.findall(src.read_text()) if d.split(".")[0] in ROOTS]
        for dep in deps:
            visit(dep)
        imports[name] = deps
        source_hashes[name] = digest(src)
        context = external_identity if not prebuilt and lib in EXTERNAL else identity
        key = [context, source_hashes[name], name, [hashes[dep] for dep in deps]]
        if prebuilt and lib in EXTERNAL:
            target = prebuilt / rel.with_suffix(".olean")
            key.append(checked[name])
            done.add(name)
        else:
            target = folder / rel.with_suffix(".olean")
        targets[name] = target
        hashes[name] = sha256(json.dumps(key).encode()).hexdigest()
        record = records.get(name, {})
        if (name not in done and record.get("key") == hashes[name] and
                target.exists() and record["olean"] == compiled_digest(target)):
            done.add(name)

    if args.build_cache:
        for module in cache_api["sources"]():
            visit(module)
    else:
        visit(args.target)
    print(f"{len(hashes)} modules in the local import closure, {len(done)} reused", flush=True)

    def save():
        tmp = folder / "replay.json.tmp"
        tmp.write_text(json.dumps(records, indent=2))
        tmp.replace(cache)

    def compile_module(name):
        target = targets[name]
        target.parent.mkdir(exist_ok=True, parents=True)
        log = logs / f"{name}.log"
        root = ROOTS[name.split(".")[0]]
        cmd = ["lean", *options, f"--root={root}", "-o", str(target), str(sources[name])]
        started = monotonic()
        with log.open("w") as output:
            result = subprocess.run(cmd, env=env, stdout=output, stderr=subprocess.STDOUT)
        if result.returncode or "declaration uses `sorry`" in log.read_text():
            raise SystemExit(f"Compilation failed at {name}. See {log}")
        return monotonic() - started, compiled_digest(target)

    save()
    running = {}
    since_save = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done) < len(hashes):
            active = set(running.values())
            ready = [n for n in hashes if n not in active and n not in done and set(imports[n]) <= done]
            for name in ready[:args.jobs - len(running)]:
                running[pool.submit(compile_module, name)] = name
            if not running:
                raise ValueError("Unresolved dependencies")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                name = running.pop(future)
                if future.exception() is not None:
                    save()
                duration, h = future.result()
                done.add(name)
                records[name] = {"key": hashes[name], "olean": h}
                print(f"{len(done)}/{len(hashes)} {name} {duration:.1f}s", flush=True)
            since_save += len(finished)
            if since_save >= 16:
                save()
                since_save = 0
    save()
    if args.build_cache:
        outputs = {name: records[name]["olean"] for name in source_hashes}
        fingerprint = cache_api["seal"](folder, external_identity, source_hashes, outputs)
        print(f"External cache SHA-256 {fingerprint}", flush=True)
    elif args.target == MAIN and not args.compile_only:
        log = folder / "verify.log"
        with log.open("w") as output:
            result = subprocess.run(["lean", *options, str(VERIFY)], env=env,
                                    stdout=output, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(f"Declaration checks failed. See {log}")
        check_log(log)


if __name__ == "__main__":
    main()
