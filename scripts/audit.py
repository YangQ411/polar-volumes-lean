"""Check the public import closure and the axioms of its declarations after lake build."""
import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "formalization"


def sources():
    for child in LIBRARY.iterdir():
        if child.name.startswith("."):
            continue
        if child.is_dir():
            yield from child.rglob("*.lean")
        elif child.suffix == ".lean":
            yield child


def module(path):
    return ".".join(path.relative_to(LIBRARY).with_suffix("").parts)


def quoted(items):
    return "#[" + ",\n".join(json.dumps(x, ensure_ascii=False) for x in items) + "]"


def driver(modules, theorems, show):
    # Pass data as strings. The Lean environment validates declaration kinds and owners.
    targets = ["(" + json.dumps(name) + ", " + json.dumps(owner) + ")"
               for name, owner in theorems]
    return """import SharpDegrees
import Strengthening.CellsTransport
import Strengthening.GlobalPolygon
import Strengthening.SmallLink
import Strengthening.Toric
import Lean
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut pending : NameSet := {}
  for m in (""" + quoted(modules) + """ : Array String) do
    pending := pending.insert m.toName
  let mut total := 0
  let mut proofs := 0
  let mut found : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if pending.contains m then
      pending := pending.erase m
      for c in data.constants do
        total := total + 1
        match c with
        | .axiomInfo _ => throwError "Project axiom {c.name}"
        | .thmInfo th =>
          proofs := proofs + 1
          if th.value.hasSorry || th.value.hasMVar || th.type.hasSorry || th.type.hasMVar then
            throwError "Incomplete proof {th.name}"
        | _ => pure ()
        for ax in (← collectAxioms c.name) do
          unless #[\u0060propext, \u0060Classical.choice, \u0060Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {c.name}"
          found := found.insert ax
  unless pending.isEmpty do
    throwError "Modules missing from the combined imports {pending.toArray}"
  let targets : Array (String × String) := #[
""" + ",\n".join(targets) + """]
  for (name, owner) in targets do
    let n := name.toName
    let some (.thmInfo th) := env.find? n | throwError "Missing theorem {name}"
    let some i := env.getModuleIdxFor? n | throwError "Missing origin {name}"
    unless env.header.moduleNames[i]! == owner.toName do
      throwError "Incorrect module for {name}"
    let deps ← collectAxioms n
    IO.println s!"{name}  {owner}  {deps}"
    if """ + ("true" if show else "false") + """ then
      let fmt ← liftTermElabM do Meta.ppExpr th.type
      IO.println fmt.pretty
  IO.println s!"Checked {targets.size} indexed theorems, {total} constants, {proofs} theorem constants"
  IO.println s!"Axioms {found.toArray}"
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--types", action="store_true", help="also print theorem types")
    args = parser.parse_args()
    modules = sorted(module(p) for p in sources())
    index = (ROOT / "docs/declarations.md").read_text(encoding="utf-8")
    entries = re.findall(r"\[\x60([\w.]+)\x60\]\(\.\./formalization/([\w/]+)\.lean(?:#L\d+)?\)", index)
    targets = [(name, file.replace("/", ".")) for name, file in entries]
    if len(modules) != 1450 or len(targets) != 191 or len(dict(targets)) != 191:
        raise SystemExit("Unexpected source or theorem count. Check the tree and index.")
    for name in modules:
        obj = LIBRARY / ".lake/build/lib/lean" / Path(*name.split(".")).with_suffix(".olean")
        if not obj.is_file():
            raise SystemExit(f"Missing {name}. Run lake build first.")
    program = driver(modules, targets, args.types)
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=LIBRARY,
                   input=program.encode("utf-8"), check=True)
    print(f"All {len(modules)} source modules loaded.")


if __name__ == "__main__":
    main()
