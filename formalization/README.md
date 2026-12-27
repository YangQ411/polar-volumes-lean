# Lean library for Sharp algebraic degrees

[Base import](SharpDegrees.lean) · [Rank, small volumes and cubic optimization](Strengthening/) · [Theorem correspondence](../docs/theorem-correspondence.md) · [Architecture](../docs/proof-architecture.md) · [Scope](../docs/formalization-scope.md) · [Reproduction record](../docs/reproducibility.md)

## Prerequisites and build

Use Git and [Elan](https://github.com/leanprover/elan) with the [pinned Lean 4.36.0 toolchain](lean-toolchain). The tested distribution includes Lake 5.0.0-src+611c117. Python 3.11 with its standard library suffices for the optional audit. The separate manuscript examples use SymPy.

Use a short writable checkout on Windows. Start in this directory. From PowerShell, limit concurrency on a shared machine before invoking Lake.

```powershell
$env:LEAN_NUM_THREADS = '2'
lean --version
lake --version
lake env lean --version
lake build
```

On other shells set the corresponding environment variable if needed. Lake uses [the manifest](lake-manifest.json) for public Git dependencies. Leave the lock in place. A new machine needs network access or a prefilled package cache. A full source build of Mathlib can be expensive. The optional Mathlib cache step, if used, belongs before the build. See the [tested setup and cache boundary](../docs/reproducibility.md).

The [Lake file](lakefile.toml) builds two libraries by default. The 25 direct imports in SharpDegrees cover the original 1,418 modules, including auxiliary examples. Strengthening contains 32 modules. The following five imports together reach every module in the repository.

~~~lean
import SharpDegrees
import Strengthening.CellsTransport
import Strengthening.GlobalPolygon
import Strengthening.SmallLink
import Strengthening.Toric
~~~

Stable historical module prefixes within this single package let readers import individual components without loading the full root. The two forwarding modules [Wach.PolarArea](Wach/PolarArea.lean) and [Wach.Cyclic](Wach/Cyclic.lean) prevent duplicate definitions in the combined environment.

## Direct dependencies

| Package | Pinned revision | Role |
| --- | --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Analysis, geometry, algebra and topology |
| [TauCeti](https://github.com/TauCetiProject/TauCeti) | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` | Auxiliary arithmetic and geometric theory |
| [LeanPOLY](https://github.com/bjbraams/lean-POLY) | `ee86ee8a5ef656c99cbf2ad1663ff06b8be8a5cd` | Polynomial irreducibility and specialization |

The manifest also pins eight transitive packages. All paths to sources shipped here are relative. The 24 files under [Excision](Excision/) are supplied directly, with their own [license](Excision/LICENSE). See [third-party notices](../NOTICES.md).

## Smaller targets

Each target below requests an object and its transitive dependencies. Use a single target for focused work, or run the following as one command. The default build includes both libraries. Run `lake build Strengthening` to build the extension with its dependencies.

```sh
lake build +Results.Model:olean +Point.Maximum:olean +Equality.Certificate:olean +Sharp.Maximum:olean +Extremal.Results:olean +Toric.Reeb:olean +Toric.Many:olean +Wach.R15_COMPARISON:olean +Applications.Metrics:olean +Strengthening.CellsTransport:olean +Strengthening.GlobalPolygon:olean +Strengthening.SmallLink:olean +Strengthening.Toric:olean
```

| Import | Start here for |
| --- | --- |
| [Results.Model](Results/Model.lean) | Real polar geometry and incidence |
| [Point.Maximum](Point/Maximum.lean) | Point-field sharpness and its scalar witness |
| [Equality.Certificate](Equality/Certificate.lean) | Rational presentation of the critical algebra |
| [Sharp.Maximum](Sharp/Maximum.lean) | Lattice constraints and integral attainment |
| [Extremal.Results](Extremal/Results.lean) | Intrinsic volume extremality |
| [Toric.Reeb](Toric/Reeb.lean) | Joint Reeb field and volume inclusion |
| [Toric.Many](Toric/Many.lean) | Simultaneous indecomposable generators |
| [Wach.R15_COMPARISON](Wach/R15_COMPARISON.lean) | Exponent families on quadrilaterals |
| [Applications.Metrics](Applications/Metrics.lean) | Four measured examples and rank comparisons |
| [Strengthening.Line](Strengthening/Line.lean) | Rational-line restriction at the actual polar minimum |
| [Strengthening.Rank](Strengthening/Rank.lean) | Reeb orbit closures, rank bounds and separation of weights |
| [Strengthening.SmallLink](Strengthening/SmallLink.lean) | Small volumes and many generating characters on the same measured link |
| [Strengthening.CellsTransport](Strengthening/CellsTransport.lean) | Cyclic indexing, row rescaling and transport of feasible tuples |
| [Strengthening.Cubic](Strengthening/Cubic.lean) | Strict inequality on each interior fiber |
| [Strengthening.GlobalPolygon](Strengthening/GlobalPolygon.lean) | Global optimum on polygons, including boundary competitors |
| [Strengthening.Toric](Strengthening/Toric.lean) | Fields and determinant factors in rational height frames |

## Inspect the proof terms and axioms

After the full build run

```sh
python ../scripts/audit.py --types
```

The [auditor](../scripts/audit.py) reads the [index](../docs/declarations.md), verifies that every local source has a compiled object and is loaded by the combined imports, and looks up all 191 indexed theorem names with their owning modules. Omit `--types` to suppress pretty-printed types. For a single declaration in your editor, use the following Lean commands.

```lean
import SharpDegrees
import Strengthening.SmallLink
import Strengthening.Toric
#check RoundFour.polygon_bound
#print axioms RoundFour.polygon_bound
#print Toric.Competitor
#check Toric.many_atoms
#check Strengthening.I2_max
#check Strengthening.I3_sequence
#print axioms Strengthening.II2_toric
```

Use `set_option pp.all true in` before a check to inspect implicit arguments. The audit walks the project's imported declaration records, rejects local axiom declarations and incomplete theorem terms and checks transitive dependencies with `Lean.collectAxioms`. The permitted logical constants are `propext`, `Classical.choice` and `Quot.sound`. The audit uses the pinned compiler and imported metadata. A clean build checks the local proofs from source. The procedure assumes a trusted Lean installation and trusted external packages and caches. It performs no separate kernel replay.

## Troubleshooting

If a checkout is slow or runs out of memory, reduce concurrency and resume the same Lake command. Preserve successful outputs. Legacy source files can produce suggestions about the Lean module system. Check Lake's exit code and the audit result. When a dependency appears stale, compare its exact Git revision and the toolchain before attempting any update. Avoid a global LEAN_PATH and keep unrelated projects out of the import path.
