# Reproducing the results

[Finite arithmetic](#arithmetic) · [Lean setup](#setup) · [Selected proofs](#selected) · [Complete build](#complete) · [Typed audit](#audit) · [Cost and evidence](#resources) · [Troubleshooting](#trouble)

Use a complete checkout of the [matching edition](edition.md). Record the revision with `git rev-parse HEAD`. All paths below start at the repository root unless a block continues in `formalization/`. Stop on a nonzero exit. In PowerShell check `$LASTEXITCODE` after each program. The examples use `python` for the selected Python 3 interpreter. Substitute `python3` if needed.

<a name="arithmetic"></a>

## Exact arithmetic without Lean

Use a fresh environment. The reference runs used Python 3.11.1 with SymPy 1.14.0. With Python 3.11 selected, create the environment at the checkout root.

```sh
python -m venv .venv
```

Activate it with `. .venv/bin/activate` on Linux or macOS or `.\.venv\Scripts\Activate.ps1` in PowerShell. Alternatively use the interpreter inside the environment directly. Install the package in that environment. Leave `PYTHONOPTIMIZE` unset and omit `-O` and `-OO`. The first check below exits unsuccessfully when assertions are disabled.

```sh
python -m pip install sympy==1.14.0
python -c "import sys, sympy; print(sys.version, sympy.__version__); sys.exit(0 if __debug__ else 1)"
python manuscript/scripts/verify.py
python manuscript/scripts/verify_c.py
```

Both programs contain their inputs and run offline after setup.

| Program | Compare with the paper | Last line |
| --- | --- | --- |
| [verify.py](../manuscript/scripts/verify.py) | Tables 1 and 4, degrees 2, 3, 8, 11 and ranks 2, 2, 3, 3. Also the separate degree-four example W and the §8 bends. | `All arithmetic checks passed.` |
| [verify_c.py](../manuscript/scripts/verify_c.py) | Appendix C, Table 5. Discriminants 3412801, 35667216 and 25425, with projections, lifts and crossing calculations. | `Appendix C checks passed.` |

The degree-eleven pentagon is P in the first script. Rounded coordinates serve the drawings. Use the exact tests for the arithmetic conclusions. These computations check individual examples. See [coverage](formalization-scope.md) for the general results.

<a name="setup"></a>

## Set up Lean

Install Git and [elan](https://lean-lang.org/install/) with the native development tools for your platform. Make Git, elan, Lean and Lake available on the shell path. The [toolchain file](../formalization/lean-toolchain) selects Lean **4.36.0**. The [Lake configuration](../formalization/lakefile.toml) and [lock](../formalization/lake-manifest.json) select all package revisions. Remove unrelated toolchain, package and import path overrides from the shell. Use a short writable directory outside a synchronizing folder.

Allow network access from the first version check. The toolchain and package setup may download files before compilation. Start at the checkout root. For a first attempt use two threads. In PowerShell replace the export line with `$env:LEAN_NUM_THREADS = '2'`.

```sh
cd formalization
export LEAN_NUM_THREADS=2
lean --version
lake --version
lake env lean --version
```

Both Lean commands should select 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The matching Lake reported `5.0.0-src+611c117`. Open this directory in the editor. The Python driver for the full audit needs only the Python 3.11 standard library.

### Retrieve dependencies

Lake resolves dependencies under `.lake/packages`. Keep the lock fixed. Avoid `lake update` on a reproduction checkout. After retrieval, compare the resolved Git revisions with the table below. For example, run `git -C .lake/packages/mathlib rev-parse HEAD` from `formalization/` and repeat with each package name from the lock. The three direct packages are LeanPOLY, TauCeti and Mathlib. The other eight are transitive. The [Excision subset](../NOTICES.md) is included locally.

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

From `formalization/`, optionally obtain matching Mathlib objects with `lake exe cache get` before the build. See the [versioned cache guide](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Cache/README.md). Binary caches require trust in their providers. Record automatic downloads as well as explicit ones. Without the cache, compiling missing dependencies can take considerably longer. For a clean project build, never restore the project’s own `.lake/build`.

<a name="selected"></a>

## Inspect a selected proof

In `formalization/`, choose one command. Counts include the requested module and all its local imports. They exclude external packages.

| Command | Local modules | Starting question |
| --- | ---: | --- |
| `lake build +Results.Model:olean` | 9 | [Which normalized chart is used?](../formalization/Results/Model.lean#L140) |
| `lake build +Strengthening.CellsTransport:olean` | 22 | [How do feasible parameters transform?](../formalization/Strengthening/CellsTransport.lean) |
| `lake build +Equality.Certificate:olean` | 57 | [What does the certificate recover?](../formalization/Equality/Certificate.lean#L138) |

For example, after the certificate build, open the linked file and inspect `RoundFour.certificate_recovery`. For a separate query create a temporary Lean file **outside** the checkout with these contents.

```lean
import Equality.Certificate
#check RoundFour.certificate_recovery
#print axioms RoundFour.certificate_recovery
```

From `formalization/` run `lake env lean` followed by the path to that file. Use `#print` for a declaration body. Put `set_option pp.all true in` immediately before a `#check` to expose implicit arguments and universes. The [library guide](../formalization/README.md#smaller-targets) lists thirteen focused targets. Their combined closure still omits 142 of the 1,450 project modules.

<a name="complete"></a>

## Build both libraries

For independent timing, start with a new checkout and perform setup without the selected builds. In `formalization/` run

```sh
lake build
```

The default targets are [SharpDegrees](../formalization/SharpDegrees.lean) and [Strengthening](../formalization/Strengthening/). Importing SharpDegrees alone reaches only the original library. Preserve the complete directory layout for the audit.

<a name="audit"></a>

## Inspect declarations and axioms

After the full build, still in `formalization/`, run

```sh
python ../scripts/audit.py --types
```

The [driver](../scripts/audit.py) checks that all local modules have compiled objects and load together through five imports. It checks local theorem terms for holes, rejects project axioms and inspects transitive axioms. For the [191 indexed theorems](declarations.md) it verifies names, theorem kind and defining modules and reports pretty-printed types and axioms. The historical union comprised `propext`, `Classical.choice` and `Quot.sound`. Historical totals were 20,903 local declaration records, including 15,935 theorem records and compiler-generated names.

Compare the actual names, types and dependencies, including implicit arguments, when investigating a discrepancy. This inspection trusts Lean and the imported packages. It performs no separate kernel replay. It cannot decide whether the formal definitions capture every hypothesis of a paper theorem. Use the [statement guide](theorem-correspondence.md) for that comparison.

<a name="resources"></a>

## Build evidence and resource planning

The following observations come from a shared x86-64 Windows system with about 32 GiB RAM and two workers. **An independent build of the complete distribution from a fresh clone remains pending.**

| Historical run | Starting conditions | Observation |
| --- | --- | --- |
| Original 1,418 modules | No project outputs. About 8.66 GB of dependency inputs and trusted caches restored locally. | 4 h 58 min 47 s, including fresh compilations of 506 TauCeti and 7 POLY modules. |
| Combined 1,450 modules | Reused the original objects and 28 of 32 additions. Recompiled four endpoints separately. | About 40 minutes across the four jobs. Warm default build 402 s, thirteen warm targets 14 s. |
| Typed audit | Complete build available | 430 s. A separate expanded comparison matched all 191 names, types, owners and axiom lists. |

The baseline retained 14.89 GB under `.lake`, including 9.84 GB of packages. The input copy overlaps this total. Sampled working sets reached about 4 GiB in aggregate. Sampling can miss peaks and count shared pages twice. As an **untested planning allowance**, start with 16–32 GiB RAM, 30–50 GB free and an overnight window. Allow substantial network traffic. Fresh transfer size and total build time are unmeasured.

<a name="trouble"></a>

## Troubleshooting and portability

- **Version or import failure.** Confirm the working directory, toolchain, Git access and actual package revisions. Look for unrelated overrides. Retry a failed download at the same revision. Report missing revisions without substituting another one.
- **Disk or memory pressure.** Reduce concurrency and resume the same command. Record that the resumed run is warm. A focused target can still require a large external dependency graph.
- **Warnings.** The combined default run recorded 1,879 warning lines, many related to module syntax. Inspect new diagnostics and check exit codes. A missing object or failed audit requires investigation.
- **Module count mismatch.** Keep scratch files outside the library. Restore the complete checkout and build both targets before running the auditor.
- **Platforms.** Windows users should avoid long paths and locked files. On Linux check case-sensitive paths and native build tools. On macOS check the native architecture, command-line tools and cache availability. Windows has the historical evidence above. Linux and macOS procedures await independent testing.

From the checkout root `python -B scripts/check_docs.py` checks local navigation and source references without Lean. The [manual workflow](../.github/workflows/check.yml) is limited to static checks and arithmetic. Treat a clean full build and typed audit on an isolated, adequately provisioned machine as separate release checks.
