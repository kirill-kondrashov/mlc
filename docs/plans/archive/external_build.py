"""Compile a part of external Lean repositories against the Mathlib of this project, without lake.

Nothing in the project is written: the .olean files go to WORK/out, the messages to WORK/logs.

    taskset -c 1-19 python3 docs/plans/archive/external_build.py WORK Name=dir[,Name=dir...] Module.One Module.Two
    J=9 (jobs) and T=600 (seconds per file) are read from the environment.

`Name` is the first part of the module names, `dir` the checkout (absolute, or relative to WORK). A second run
continues: a file is built again only if its source or a file that it imports is newer than its .olean. After the build check the axioms:
LEAN_PATH as printed, a file with `import Module` and `#print axioms theorem`, run with `lean`. The answer must be only
propext, Classical.choice, Quot.sound (sorryAx or Lean.ofReduceBool: refuse).
"""
import os
import re
import subprocess
import sys
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

WORK = os.path.abspath(sys.argv[1])
ROOTS = {k: os.path.join(WORK, v) for k, v in (a.split("=") for a in sys.argv[2].split(","))}
PACKAGES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../.lake/packages")
JOBS, LIMIT = int(os.environ.get("J", "9")), int(os.environ.get("T", "600"))
OUT, LOGS = os.path.join(WORK, "out"), os.path.join(WORK, "logs")
OPTIONS = ["-DmaxHeartbeats=1000000", "-DmaxSynthPendingDepth=3", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true"]


def source(module):
    root = ROOTS.get(module.split(".")[0])
    return root and os.path.join(root, module.replace(".", "/") + ".lean")


def closure(modules):
    seen, stack = {}, list(modules)
    while stack:
        m = stack.pop()
        if m in seen or not source(m):
            continue
        with open(source(m)) as f:
            seen[m] = [i for i in re.findall(r"^\s*(?:public )?(?:meta )?import (?:all )?([\w.«»]+)", f.read(), re.M) if source(i)]
        stack += seen[m]
    return seen


def olean(module):
    return os.path.join(OUT, module.replace(".", "/") + ".olean")


def up_to_date(needs):
    """The modules whose .olean is newer than the source and than the .olean of every import."""
    time_of, known = lambda f: os.path.getmtime(f) if os.path.exists(f) else 0, {}

    def fresh(m):
        if m not in known:
            t = time_of(olean(m))
            known[m] = t > time_of(source(m)) and all(fresh(d) and time_of(olean(d)) <= t for d in needs[m])
        return known[m]
    return {m for m in needs if fresh(m)}


def compile_one(module, env):
    o, start = olean(module), time.time()
    os.makedirs(os.path.dirname(o), exist_ok=True)
    try:
        r = subprocess.run(["nice", "lean", "-R", ROOTS[module.split(".")[0]], *OPTIONS, "-o", o, "-i", o[:-5] + "ilean", source(module)], env=env, capture_output=True, text=True,
                           timeout=LIMIT)
        ok, text = r.returncode == 0, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        ok, text = False, "error: TIMEOUT"
    with open(os.path.join(LOGS, module), "w") as f:
        f.write(text)
    if not ok and os.path.exists(o):
        os.remove(o)
    return ok, time.time() - start, text.count(": error")


def main():
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(LOGS, exist_ok=True)
    libs = [os.path.join(PACKAGES, d, ".lake/build/lib/lean") for d in sorted(os.listdir(PACKAGES))]
    env = dict(os.environ, LEAN_PATH=":".join([OUT] + [os.path.realpath(p) for p in libs if os.path.isdir(p)]), LEAN_NUM_THREADS="2")
    print("LEAN_PATH=" + env["LEAN_PATH"])
    needs = closure(sys.argv[3:])
    done, bad, run = up_to_date(needs), {}, {}
    with ThreadPoolExecutor(JOBS) as pool:
        while True:
            for m in needs:
                if m not in done and m not in bad and m not in run and all(d in done for d in needs[m]):
                    run[m] = pool.submit(compile_one, m, env)
            if not run:
                break
            wait(run.values(), return_when=FIRST_COMPLETED)
            for m in [m for m, f in run.items() if f.done()]:
                ok, seconds, errors = run.pop(m).result()
                if ok:
                    done.add(m)
                else:
                    bad[m] = errors
                print("ok " if ok else "BAD", m, f"{seconds:.0f}s", "" if ok else errors, f"{len(done)}/{len(needs)}", flush=True)
    print(f"built {len(done)} of {len(needs)}; failed {len(bad)}; blocked {len(needs) - len(done) - len(bad)}")


main()
