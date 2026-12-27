# Edition and citation

[Project overview](../README.md) · [Statement guide](theorem-correspondence.md) · [Change history](../CHANGELOG.md)

## Which paper does this code accompany?

Yang Qu, *Sharp algebraic degrees of minimum polar areas and toric Sasaki–Einstein volumes*, manuscript dated **27 December 2026**, 70 pages. The public manuscript link is pending. Page references, theorem numbers and LaTeX labels in this repository refer to that edition.

**Polar Volumes Companion, version 1.0** identifies the original combined paper and code. **Polar Volumes Lean** is the separate software distribution. Its first intended version is **1.0.0**, currently unreleased. The Lake package version `SharpDegrees 0.1.0` describes the underlying library.

The complete Lean tree, toolchain and dependency pins, arithmetic programs, declaration index and audit driver are unchanged. The software distribution revises the guides and adds navigation, citation metadata and static checks. Only the programs and their license remain under `manuscript/scripts/`, so the instructions on p. 51 still apply. The paper and its production sources are distributed separately.

## How to cite the work

Cite the paper for mathematical results. For a calculation or formal proof inspection, cite the software separately and record the exact revision from `git rev-parse HEAD`. If reporting a comparison, also give the printed statement number and qualified Lean name. The [citation metadata](../CITATION.cff) identifies the software and records the manuscript as a related work.

```bibtex
@unpublished{QuPolarDegrees,
  author = {Qu, Yang},
  title  = {Sharp algebraic degrees of minimum polar areas and toric {Sasaki--Einstein} volumes},
  year   = {2026},
  note   = {Manuscript dated 27 December 2026}
}

@misc{QuPolarVolumesLean,
  author = {Qu, Yang},
  title  = {Polar Volumes {Lean}},
  note   = {Unreleased software for the manuscript dated 27 December 2026}
}
```

Append the revision used to the software note. For a released version use its actual version, date and persistent identifier when available. Keep the edition date if the published numbering changes.
