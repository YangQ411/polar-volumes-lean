# Reproducing the results

[Project overview](../README.md) · [Statement guide](theorem-correspondence.md) · [Paper edition](edition.md) · [Resources](#resources) · [Troubleshooting](#trouble)

Choose a route according to the evidence you need. You can read the proofs or check the arithmetic without installing Lean.

| Route | What you can check |
| --- | --- |
| [A · Read](#reading) | Follow a paper statement to its Lean components. |
| [B · Calculate](#arithmetic) | Reproduce the exact examples with Python. |
| [C · Select](#selected) | Compile one proof component and its imports. |
| [D · Rebuild](#complete) | Compile both libraries in a fresh checkout. |
| [E · Inspect](#audit) | Read types and axioms for one theorem after C or audit the whole project after D. |

**Choose C or D before the first build.** Running the default build after C gives an incremental build. For a clean project build use a separate checkout.

## Identify the sources

These instructions use Bash on Ubuntu 24.04.1 LTS, x86-64 under WSL2. Begin in a complete checkout of Polar Volumes Lean. Run one command at a time and stop at the first error. Record the revision and the identity of the formalization directory from the repository root.

```sh
git rev-parse HEAD
git rev-parse HEAD:formalization
git status --short
```

The [paper](https://arxiv.org/abs/2612.46570) cites [version 1.0.0](https://doi.org/10.5281/zenodo.25730492), tagged [v1.0.0](https://github.com/YangQ411/polar-volumes-lean/releases/tag/v1.0.0) at commit `7c28edd00282c941fedcebc98cd35e81709c929d`. The archived ZIP has MD5 `c2154f07dd545a494ced623dd9c1e820`.

The independent reproduction used commit `88bed9cd1bfdd5364fe256f301b62fe051964de4` and formalization tree `ced9a13661f14943cf1be1f117958dc6319ebfdf`. An editorial update can change the commit without changing that tree. In a fresh checkout the last command should print nothing. A source archive without Git metadata needs a separately established identity.

<a name="reading"></a>

## A · Read without installing Lean

Start with the [42 statements](theorem-correspondence.md#find-a-statement). For [Theorem B](theorem-correspondence.md#paper-theorem-b), compare [`RoundFour.polygon_equality`](../formalization/Equality/Main.lean#L23) with [`RoundFour.certificate_recovery`](../formalization/Equality/Certificate.lean#L138). The first gives the equality conditions. The second concerns finite rational data for a fixed presentation. The effective search procedure in [Proposition 5.5](theorem-correspondence.md#paper-proposition-5-5) has partial coverage. Consult [scope](formalization-scope.md) for the conventional arguments and [proof architecture](proof-architecture.md) for how the pieces fit together.

A browser or editor suffices. If a link fails in a local viewer, search for the printed number or the final component of the qualified name. With Git and Python 3.12 you can optionally check the references from the root.

```sh
git grep -n 'theorem certificate_recovery' -- formalization/Equality/Certificate.lean
python3 -B scripts/check_docs.py
```

Expect the theorem at line 138 for the tree above. The static check should report 42 statements, 191 theorem links and 11 pins. Link counts can change with the guides. This checks navigation and structure without evaluating proofs.

<a name="arithmetic"></a>

## B · Reproduce the exact examples

Use Python 3 with working virtual environments and pip. The independent Linux run used Python 3.12.3, SymPy 1.14.0 and mpmath 1.3.0. The original 70-page manuscript in Polar Volumes Companion 1.0 reports Python 3.11.1 and SymPy 1.14.0 for the earlier run. Start at the checkout root with an unused environment path. Leave `PYTHONOPTIMIZE` unset and assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip --version
python -m pip install sympy==1.14.0 mpmath==1.3.0
python -c "import sys; sys.exit(0 if __debug__ else 1)"
python manuscript/scripts/verify.py
python manuscript/scripts/verify_c.py
```

Confirm that pip belongs to the new environment. The assertion check succeeds silently. Each program must exit successfully.

- [verify.py](../manuscript/scripts/verify.py) ends with `All arithmetic checks passed.`
- [verify_c.py](../manuscript/scripts/verify_c.py) ends with `Appendix C checks passed.`

Both scripts carry their own inputs. The environment occupied about 100 MB. After installation the scripts took about 2.5 and 1.3 seconds respectively on the tested machine.

**Find the two pentagons.** In the first program’s output look for `O vertices` and `P vertices`. The latter denotes P₁₁. Under `Primitive polynomial of rho`, the highest powers are `z**8` and `z**11`, respectively. The corresponding three-row frequency minors are `-8055854414208` and `-60051870720`. Both are nonzero, giving rank three in each case. Compare the [paired diagrams](../README.md#two-pentagons-and-the-msy-prediction) with [Theorem 11.1](theorem-correspondence.md#paper-theorem-11-1).

For a shorter calculation, look under `Q vertices`. Find the primitive polynomial `1296*z**2 - 368*z - 1`, the power determinant `2` modulo `5`, and the frequency minor `-3`. Compare with §2 and Appendix A. The rounded coordinates are for plotting. The table below summarizes the exact checks.

| Diagram | Normalized volume degree | Reeb rank |
| --- | ---: | ---: |
| Q | 2 | 2 |
| H | 3 | 2 |
| O | 8 | 3 |
| P₁₁ (printed as P) | 11 | 3 |

The first program also checks the degree-four example W and the §8 bends. The second gives discriminants 3412801, 35667216 and 25425 for Appendix C and checks projections, lifts, crossings and a quartic. These are finite computations. General degree laws, geometric realization and [smooth classification](theorem-correspondence.md#paper-theorem-11-1) require their own arguments.

<a name="setup"></a>

## Shared setup for C and D

Install Git, the native development tools and [Lean via elan](https://lean-lang.org/install/). Make the elan toolchain selectors available on the shell path. Use a short writable path on the Linux filesystem, outside synchronizing folders. Start with no unrelated toolchain, package or import overrides. Allow network access before the first version check.

For D, [prepare a fresh checkout](#complete) first. Run the following from the root of the checkout chosen for C or D.

```sh
cd formalization
export LEAN_NUM_THREADS=2
lean --version
lake --version
lake env lean --version
```

Stay in `formalization/` for C, D and E. Both Lean commands should select 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Lake reported `5.0.0-src+611c117`. `lean-toolchain` selects the compiler. `lakefile.toml` and `lake-manifest.json` specify three direct and eight transitive Git packages. Resolution through `lake env` fetched all eleven revisions on the tested system. Keep the lock unchanged. Do not run `lake update` on this checkout.

If you trust the binary cache, use this optional step before compiling.

```sh
lake exe cache get
```

See the [pinned Mathlib cache guide](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Cache/README.md). Account for automatic downloads as well. Skipping this command alone cannot establish a cache-free build. Trust in the retrieved packages and binary providers matters.

Continue with [a selected target](#selected) or [the complete build](#complete) after checking the revisions below.

### Check dependency revisions

For each package below use `git -C .lake/packages/mathlib rev-parse HEAD` and `git -C .lake/packages/mathlib status --short --untracked-files=no` with the directory name substituted. Expect the pinned revision and no tracked changes. Check the remote with `git -C .lake/packages/mathlib remote get-url origin` against the manifest. Recheck after compilation. See [source notices](../NOTICES.md) for the included Excision subset.

| Public origin | Revision |
| --- | --- |
| [LeanPOLY](https://github.com/bjbraams/lean-POLY/commit/ee86ee8a5ef656c99cbf2ad1663ff06b8be8a5cd) | `ee86ee8a5ef656c99cbf2ad1663ff06b8be8a5cd` |
| [TauCeti](https://github.com/TauCetiProject/TauCeti/commit/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| [mathlib](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| [plausible](https://github.com/leanprover-community/plausible/commit/054b228ce0ac61d767c6e71ba73a24728f191b72) | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/commit/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| [importGraph](https://github.com/leanprover-community/import-graph/commit/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/commit/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| [aesop](https://github.com/leanprover-community/aesop/commit/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| [Qq](https://github.com/leanprover-community/quote4/commit/ff055a2fcc835935e0ae607339b455a5f5896b4b) | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| [batteries](https://github.com/leanprover-community/batteries/commit/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| [Cli](https://github.com/leanprover/lean4-cli/commit/50810f72af7618bee62fe9800dc26e806c188703) | `50810f72af7618bee62fe9800dc26e806c188703` |

<a name="selected"></a>

## C · Compile a selected proof component

For a first check of the finite certificate in Theorem B, follow [setup](#setup) and run this command in `formalization/`.

```sh
lake build +Equality.Certificate:olean
```

Look for exit zero and `.lake/build/lib/lean/Equality/Certificate.olean`. Then [inspect the result](#audit). This target brings in the equality test as well. It reaches 57 project modules. A small local count can still involve substantial external packages.

The table gives the 13 targets exercised together. Letters within the table identify manuscript theorems. Each row can be requested on its own. Counts include that module and its local imports, exclude external packages and overlap across rows. Only the three marked with an asterisk were also exercised separately.

| Question or component | Command | Local modules |
| --- | --- | ---: |
| Polar geometry and the chart | `lake build +Results.Model:olean` * | 9 |
| A · Point field and simultaneous attainment | `lake build +Point.Maximum:olean` | 145 |
| B · Equality and finite data | `lake build +Equality.Certificate:olean` * | 57 |
| Lattice sharpness | `lake build +Sharp.Maximum:olean` | 134 |
| C · Intrinsic volume extremality | `lake build +Extremal.Results:olean` | 1,175 |
| C · Reeb field and normalized volume | `lake build +Toric.Reeb:olean` | 1,186 |
| D · Many generators before imposing a volume cap | `lake build +Toric.Many:olean` | 1,190 |
| Quadrilateral exponent comparison | `lake build +Wach.R15_COMPARISON:olean` | 69 |
| Four measured examples | `lake build +Applications.Metrics:olean` | 791 |
| Transport of feasible parameters | `lake build +Strengthening.CellsTransport:olean` * | 22 |
| Polygonal cubic optimum | `lake build +Strengthening.GlobalPolygon:olean` | 142 |
| C · Rank bounds and D · Simultaneous small-volume construction | `lake build +Strengthening.SmallLink:olean` | 1,205 |
| Toric cubic in rational frames | `lake build +Strengthening.Toric:olean` | 1,227 |

For Theorem C, `Toric.Reeb` alone omits the rank argument. `Strengthening.SmallLink` includes `Strengthening.Rank` and `Toric.Many`. To request only the rank module with its own dependencies use `lake build +Strengthening.Rank:olean`, a direct application of the same syntax without a separate timing. For Theorem B, include `Point.Maximum` when following the point-field component.

The [combined command](../formalization/README.md#smaller-targets) exercises all thirteen targets. It reaches **1,308 of 1,450 project modules**. The 142 omitted modules include six that define declarations in the statement guide.

| Omitted module | Where it matters |
| --- | --- |
| `Fwd.RoundReal` | [C](theorem-correspondence.md#paper-theorem-c) · round sphere |
| `Toric.Weights` | [D](theorem-correspondence.md#paper-theorem-d) · general weight maximum |
| `RoundTwo.NodesInitial` | [4.2](theorem-correspondence.md#paper-lemma-4-2) · local crossing terms |
| `Results.MinimumDensity` | [6.1](theorem-correspondence.md#paper-theorem-6-1) · dominance and density |
| `Sharp.Anchored` | [8.2](theorem-correspondence.md#paper-lemma-8-2) · anchored chain |
| `Wach.R13_DATA_IMAGE` | [C.1](theorem-correspondence.md#paper-lemma-c-1) · statistical data image |

Use [route D](#complete) to include all of them. Each of Theorems A–D has collective coverage. Compiling a component alone cannot establish the entire printed statement.

<a name="complete"></a>

## D · Rebuild the complete project

**Choose the checkout.** Begin with an unused checkout of the same revision. If you already ran route C, keep that tree separate. A reader with an existing Git checkout can create a second local copy at an unused sibling path. In a fresh shell at the **original root**, the following commands select the original revision even if it differs from the default branch.

```sh
revision=$(git rev-parse HEAD)
git clone --no-local . ../polar-volumes-clean
cd ../polar-volumes-clean
git switch --detach "$revision"
git rev-parse HEAD
git status --short
test ! -e formalization/.lake
```

**Check the starting state.** Perform [setup](#setup) in the fresh copy and skip route C. In `formalization/` confirm there are no local project build outputs or alternate libraries supplying them. A clean run should have no unrelated project path in the output and the directory test should exit zero. External package objects and Lake configuration objects such as `.lake/config/3/lakefile.olean` are separate. The following guard checks the normal project output directory. Review unexpected search paths separately.

```sh
lake env printenv LEAN_PATH
test ! -e .lake/build
```

**Build.** Once the checks pass, run the default build from `formalization/`.

```sh
lake build
```

Expect exit zero. The two defaults are `SharpDegrees` and `Strengthening`. The former reaches 1,418 local modules. The extension brings the combined count to 1,450. The independent run compiled all 1,450 from source. Its job count also included other work. Use route E to confirm the objects load together. If you continue from route C instead, this command can reuse its outputs. Label that run incremental.

**Meaning of clean.** In the documented reproduction, two fresh checkouts came from a local Git bundle. The complete build began without any project object or project build directory. It reused only the verified external package directory from the focused work, including cached Mathlib objects and 506 TauCeti and seven POLY modules compiled earlier. There were 9,648 external objects before and after. A separate checkout resolving its own dependencies as above can spend more time downloading or compiling them. Never restore local project objects for a clean run.

<a name="audit"></a>

## E · Inspect declarations and axioms

**One theorem after route C.** After building `Equality.Certificate`, run this from `formalization/`. It uses standard input to keep scratch sources outside the project tree.

```sh
lake env lean --stdin <<'LEAN'
import Equality.Certificate
#check RoundFour.certificate_recovery
#print axioms RoundFour.certificate_recovery
LEAN
```

The type includes rational presentation data (`RoundTwo.CData`) and a soundness clause with a finite basis and characteristic polynomial. Expect the axioms `propext`, `Classical.choice` and `Quot.sound`, in any order. Read the source imports to trace module dependencies. Insert `#print RoundFour.certificate_recovery` for the proof body, or place `set_option pp.all true in` directly above `#check` to expand implicit arguments. A printed axiom list describes logical dependencies. It does not enumerate all intermediate lemmas.

**All indexed theorems after route D.** Keep the entire checkout and its layout intact. From `formalization/`, with the standard library of Python 3.12 available, run

```sh
python3 ../scripts/audit.py --types
```

Expect exit zero. The reference run ended with

```text
Checked 191 indexed theorems, 20903 constants, 15935 theorem constants
Axioms #[Quot.sound, Classical.choice, propext]
All 1450 source modules loaded.
```

The [auditor](../scripts/audit.py) requires an object for each source and checks the combined imports, local axiom declarations, theorem types and bodies for admissions or metavariables, and transitive axiom usage across local declaration records. It resolves the 191 entries from the [declaration index](declarations.md) as theorems in their specified defining modules. With `--types` it prints their types. The constants include generated names. No such count measures manuscript coverage.

A separate comparison with the earlier library found exact agreement for the type expressions and ordered universe parameters of all 246 inspected declarations, including 191 indexed theorems and 55 additional guide entries. Their transitive dependencies used only `propext`, `Classical.choice` and `Quot.sound`. The public auditor does **not** run that comparison. Pretty printing may omit information. The checks assume the compiler, imported metadata, packages and cache providers are trusted. They neither replay the kernel independently nor establish that the paper and Lean use identical hypotheses. Consult the [correspondence](theorem-correspondence.md) and [scope](formalization-scope.md) guides for that question.

<a name="resources"></a>

## Planning time and space

These observations describe one Ubuntu 24.04.1 WSL2 run with a Core i9-13900HX host, around 15.5 GiB of guest RAM, 4 GiB swap and `LEAN_NUM_THREADS=2`. The measurements are specific to that run.

| Task | Observed on that machine | Starting state |
| --- | --- | --- |
| Three small targets in sequence, Model, CellsTransport, Certificate | 35, 35 and 70 seconds | External cache prepared, earlier targets reused |
| All 13 selected targets together | About 44 minutes | 77 local objects already built, includes some external compilation |
| Complete default build | About 43 minutes | No local objects, verified external dependencies reused |
| Public typed audit | About 7 seconds | Full project build available |

The similar durations of the two large builds reflect different starting states. Neither time measures an installation from scratch. No transfer-byte total was measured. The reproduction occupied about 20.7 GB of apparent disk space for two checkouts, shared dependencies and the isolated toolchain environment. Approximately 9.0 GB went to packages, 3.7 GB to selected project builds and 4.1 GB to the full project build. Sampled aggregate process memory during the full build reached roughly 9.2 GiB. Shared pages can count twice and sampling can miss peaks. As a conservative allowance, plan for 16–32 GiB of RAM, 30–50 GB free disk and an overnight window. Check actual host free space when running under WSL2.

This evidence concerns the specified Ubuntu guest. Native Windows and macOS remain unverified for this distribution. Anonymous repository access, a cache-free rebuild, byte-identical objects and hosted workflow execution are outside this result. The manual workflow at `.github/workflows/check.yml` covers documentation and arithmetic only.

<a name="trouble"></a>

## Troubleshooting

- **Broken link or wrong result.** Match the edition first. Use the printed number for the guide, the qualified name for the source and the exact commit for a line reference.
- **Virtual environment lacks pip.** The tested Ubuntu installation lacked `ensurepip`. It needed a separate pip bootstrap inside the isolated interpreter. The simplest prerequisite is a Python installation with matching virtual environment support, such as Ubuntu’s `python3.12-venv` for Python 3.12. After provisioning it, start with an unused environment directory and check `python -m pip --version`. Avoid a global package installation.
- **Assertions or imports fail.** Leave `PYTHONOPTIMIZE` unset and omit `-O` and `-OO`. Both scripts reject disabled assertions. Check the interpreter and installed versions in route B. A failed arithmetic assertion needs investigation, even if the drawing agrees.
- **Wrong version, missing package or cache failure.** Confirm the working directory, shell path, exact lock, Git and network access. Avoid global `LEAN_PATH` and toolchain overrides. Retry retrieval at the same revision or allow additional time for local dependency compilation. Report unavailable pins without substitution.
- **Memory or disk pressure.** Check the host and guest. Reduce concurrency, for example with `export LEAN_NUM_THREADS=1`, then resume the same command. Record the resumed run as warm. A large external dependency graph can dominate a small local target.
- **Warnings or failures.** The reference build emitted 1,879 warning headers, many concerning legacy module syntax. Inspect new diagnostics and exit codes. A successful build with warnings still needs its own trust audit.
- **Audit missing objects or names.** Run both defaults first. Keep scratch files outside `formalization/`. Check the source set, the unchanged declaration index and the directory layout. Never weaken the checks to suppress a mismatch.

For a discrepancy record the revision, platform, toolchain, package revisions, initial cache state, working directory, exact command, exit code and first relevant diagnostic. Add the paper number and declaration when applicable. Omit personal paths and credentials.
