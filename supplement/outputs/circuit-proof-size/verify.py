"""Fresh build, transitive axiom check and kernel replay for the PUB49 supplement."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KEYS = [
    "Fast.near_exponential", "Fast.unconditional", "Fast.elementary",
    "Fast.paper_bound", "Fast.fixed_power", "Fast.sharp", "Fast.compare_cost",
    "Fast.hash_circuits", "Fast.sampler", "Fast.uniform_sample", "Fast.block_laws",
    "Fast.decode", "Fast.sampled", "Fast.field_step", "Fast.quotient_digit",
    "Fast.binary_exists", "Fast.embed",
    "theorem_one", "all_tables", "written_bound", "every_equation", "every_wire",
    "simultaneous", "globalExpansion", "restriction_bound", "Expansion.psd",
    "common_functional", "no_reuse", "Check.gram_zero_iff",
    "Check.four_eval", "Check.validity_iff_unsat", "Check.written_factors",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = """
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option pp.proofs false
#print Pub49.Fast.Exponential
#print Pub49.Fast.rate
#print Pub49.Fast.base
#print Pub49.Fast.ell
#print Pub49.Fast.paperCost
#print Pub49.Fast.lg
#print Pub49.Fast.factor
#print Pub49.Fast.FastProduct
#print Pub49.Fast.Convolution
#print Pub49.Fast.wordCost
#print Pub49.Fast.ports
#print Pub49.Fast.Prog
#print Pub49.Raw
#print Pub49.HashCircuits
#print Pub49.Hard
#print Pub49.Refutation
#print Pub49.Refutation.size
#print Pub49.Equation
#print Pub49.Witness
#print Pub49.Check.candidate
run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  let mut total := 0
  let mut compiled := 0
  let mods : Array String := @MODULES@
  for md in mods do
    let some idx := env.getModuleIdx? md.toName | throwError "missing {md}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "missing {md}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing {n}"
      match ci with
      | .axiomInfo _ =>
        if !ci.isUnsafe then throwError "local assumption {n}"
        compiled := compiled + 1
      | .thmInfo _ =>
        let (_, next) := ((CollectAxioms.collect n).run env).run closure
        closure := next
        total := total + 1
      | _ => pure ()
  IO.println ("Compiler-only unsafe placeholders outside proofs " ++ toString compiled)
  IO.println ("Theorem declarations including generated ones " ++ toString total)
  IO.println ("Transitive axioms " ++ (toJson (closure.axioms.toList.map Name.toString)).compress)
"""


def require(p, why):
    if not p:
        raise RuntimeError(why)


def verify(build, lean, mathlib, replay, record=print):
    lake = mathlib.resolve() / ".lake"
    libs = [lake / "build/lib"]
    libs += [p / ".lake/build/lib" for p in sorted((lake / "packages").iterdir()) if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build] + libs)), LEAN_NUM_THREADS="4")

    def run(*args):
        cmd = [str(lean.resolve())] + list(map(str, args))
        p = subprocess.run(cmd, env=env, cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = p.stdout.decode("utf8", "replace").strip()
        require(not p.returncode and "sorryAx" not in out and "warning:" not in out, out or cmd)
        return out

    version = run("--version")
    require("version 4.12.0," in version, version)
    record(version)
    files = {p.stem: p for p in sorted(HERE.glob("Pub49*.lean"))}
    require(len(files) >= 40, "Missing PUB49 modules")
    deps, raw = {}, {}
    for name, path in files.items():
        raw[name] = src = path.read_text(encoding="utf8")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", src), name)
        imports = re.findall(r"^import\s+([\w.]+)$", src, re.M)
        require(all(n in files or n.startswith("Mathlib.") for n in imports), name)
        deps[name] = [n for n in imports if n in files]
    done = []
    while len(done) < len(files):
        ready = [n for n in files if n not in done and all(d in done for d in deps[n])]
        require(ready, "cyclic or missing imports")
        for name in ready:
            dest = build / (name + ".olean")
            require(not dest.exists(), "Build directory must be fresh")
            out = run("--root=" + str(HERE), "-o", dest, files[name])
            require(not out, out)
            done.append(name)
            record("Compiled " + name)
    probe = build / "Audit.lean"
    probe.write_text("".join("import " + n + "\n" for n in done)
                     + AUDIT.replace("@MODULES@", "#" + json.dumps(done))
                     + "".join(f"#check Pub49.{k}\n#print axioms Pub49.{k}\n" for k in KEYS),
                     encoding="utf8")
    audit = run(probe)
    reports = re.findall(r"^'Pub49\.([^']+)' (?:depends on axioms|does not depend on any axioms)", audit, re.M)
    require(reports == KEYS, reports)
    axs = json.loads(re.search(r"^Transitive axioms (.+)$", audit, re.M)[1])
    require(set(axs) <= ALLOWED, axs)
    total = int(re.search(r"^Theorem declarations including generated ones (\d+)", audit, re.M)[1])
    record(audit)
    result = run("--run", replay.resolve(), *done)
    require(result == f"Kernel replay passed for {total} theorems from {len(done)} local modules.", result)
    require(all(p.read_text(encoding="utf8") == raw[n] for n, p in files.items()), "Source changed during build")
    record(result)
    record("The elementary finite bound and near-exponential corollary have no circuit premise. "
           "The sharp Theorem 1 budget and fixed-power corollary use FastProduct. "
           "Theorem 5 covers the algebraic checks and reduction. See the proof map for scope.")
    return deps


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mathlib", type=Path, default=ROOT/"work/m")
    ap.add_argument("--lean", type=Path, default=ROOT/"work/lean-4.12.0-windows/bin/lean.exe")
    ap.add_argument("--replay", type=Path, default=HERE.parent/"carry-scaling-audit/Replay.lean")
    args = ap.parse_args()
    with TemporaryDirectory(prefix="pub49-") as fresh:
        verify(Path(fresh), args.lean, args.mathlib, args.replay)
