#!/usr/bin/env python3
"""Parallel per-module standalone `leanchecker` replay for all non-umbrella
modules in the `Erdos128` import closure.

Run from the repository root (after building `Erdos128` in `lean/`):
    python3 scripts/replay_bound43_parallel.py --workers 6
"""
import argparse
import os
import shutil
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path


def resolve_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / name
    if elan.exists():
        return str(elan)
    raise FileNotFoundError(f"Could not locate `{name}` on PATH or in ~/.elan/bin")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--root-module", default="Erdos128")
    ap.add_argument(
        "--log-file",
        default="",
        help="Optional path (relative to repo root or absolute) to write per-module TSV results.",
    )
    args = ap.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    lean_dir = repo_root / "lean"
    os.chdir(lean_dir)

    lake_bin = resolve_tool("lake")
    env = os.environ.copy()
    lp = subprocess.check_output([lake_bin, "env", "printenv", "LEAN_PATH"], env=env, text=True).strip()
    sysroot = subprocess.check_output([lake_bin, "env", "lean", "--print-prefix"], env=env, text=True).strip()
    env["LEAN_PATH"] = lp

    lean_bin = str(Path(sysroot) / "bin" / "lean")
    checker = str(Path(sysroot) / "bin" / "leanchecker")

    code = (
        f"import {args.root_module}\n"
        "open Lean in run_cmd do\n"
        "  for m in (<- getEnv).header.moduleNames do\n"
        "    if Name.isPrefixOf `Erdos128 m && m != `Erdos128 then IO.println m\n"
    )
    res = subprocess.run([lean_bin, "--stdin"], input=code, env=env, text=True, capture_output=True, check=True)
    mods = [line.strip() for line in res.stdout.splitlines() if line.strip().startswith("Erdos128.")]
    if not mods:
        raise RuntimeError("No non-umbrella Erdos128.* modules found")

    def weight(m: str) -> int:
        p = lean_dir / ".lake" / "build" / "lib" / "lean" / (m.replace(".", "/") + ".olean")
        sz = p.stat().st_size if p.exists() else 0
        bonus = 0
        if ".Orbits" in m:
            bonus = 500_000_000
        elif ".Checks" in m:
            bonus = 300_000_000
        elif ".Cache" in m:
            bonus = 200_000_000
        elif ".Data" in m:
            bonus = 100_000_000
        return -(bonus + sz)

    mods.sort(key=weight)
    print(f"Replaying {len(mods)} non-umbrella Erdos128.* modules with {args.workers} worker(s)...", flush=True)

    use_gnu_time = Path("/usr/bin/time").exists()
    t0 = time.perf_counter()

    def check_mod(m: str):
        s = time.perf_counter()
        cmd = ["/usr/bin/time", "-v", checker, m] if use_gnu_time else [checker, m]
        p = subprocess.run(cmd, env=env, text=True, capture_output=True)
        dt = time.perf_counter() - s
        rss_kb = 0
        for line in p.stderr.splitlines():
            if "Maximum resident set size" in line:
                rss_kb = int(line.split(":")[-1].strip())
        if p.returncode != 0:
            raise RuntimeError(f"FAILED {m} rc={p.returncode}\nstdout={p.stdout}\nstderr={p.stderr}")
        return m, dt, rss_kb

    done = 0
    max_rss = 0
    max_mod = ""
    tot_cpu = 0.0
    slowest = []
    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(check_mod, m): m for m in mods}
        for f in as_completed(futs):
            m, dt, rss_kb = f.result()
            done += 1
            tot_cpu += dt
            if rss_kb > max_rss:
                max_rss, max_mod = rss_kb, m
            slowest.append((dt, rss_kb, m))
            if done % 25 == 0 or done == len(mods) or dt >= 60:
                elapsed = time.perf_counter() - t0
                print(
                    f"[{done:3d}/{len(mods)}] {m}: {dt:.1f}s, {rss_kb/1024:.0f} MiB | "
                    f"wall={elapsed:.1f}s, peak={max_rss/1048576:.2f} GiB ({max_mod})",
                    flush=True,
                )

    wall = time.perf_counter() - t0
    slowest.sort(reverse=True)
    if args.log_file:
        log_path = Path(args.log_file)
        if not log_path.is_absolute():
            log_path = repo_root / log_path
        log_path.parent.mkdir(parents=True, exist_ok=True)
        rows = ["module\telapsed_s\trss_kib\tstatus"]
        for dt, rss_kb, m in sorted(slowest, key=lambda x: x[2]):
            rows.append(f"{m}\t{dt:.3f}\t{rss_kb}\tPASS")
        log_path.write_text("\n".join(rows) + "\n", encoding="utf-8")
        print(f"Wrote per-module replay log ({len(slowest)} modules) to {log_path}", flush=True)
    print(f"\n=== ALL {done}/{len(mods)} NON-UMBRELLA MODULES PASSED LEANCHECKER ===", flush=True)
    print(f"Wall: {wall:.2f}s ({wall/60:.2f} min), Sum time: {tot_cpu:.2f}s ({tot_cpu/60:.2f} min), Utilization: {tot_cpu/wall:.2f}x", flush=True)
    if max_rss:
        print(f"Peak single-module RSS: {max_rss} KiB ({max_rss/1048576:.2f} GiB) on {max_mod}", flush=True)
    print("Top 10 slowest modules:", flush=True)
    for dt, rss_kb, m in slowest[:10]:
        print(f"  {dt:7.1f}s  {rss_kb/1024:6.0f} MiB  {m}", flush=True)


if __name__ == "__main__":
    main()
