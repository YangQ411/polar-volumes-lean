# Edition and citation

[Project overview](../README.md) · [Statement guide](theorem-correspondence.md) · [Change history](../CHANGELOG.md)

## Which paper does this code accompany?

Yang Qu, *Sharp algebraic degrees of minimum polar areas and toric Sasaki–Einstein volumes*, manuscript, 69 pages. Page references, theorem numbers and LaTeX labels in this repository refer to that edition.

**Polar Volumes Lean** contains the formal proofs and arithmetic programs. Reference [36] in the manuscript cites [version 1.0.0 on Zenodo](https://doi.org/10.5281/zenodo.25730492). The [statement guide](theorem-correspondence.md) gives the pages in the edition above. Use statement numbers and LaTeX labels to compare editions.

**Polar Volumes Companion, version 1.0** identifies the earlier combined paper and code. The version `SharpDegrees 0.1.0` in the Lake configuration identifies the Lean library. Neither number denotes a release of Polar Volumes Lean.

The [reproduction guide](reproducibility.md) gives the commands for the two programs in [manuscript/scripts](../manuscript/scripts/), the Lean builds and the declaration audit.

## How to cite the work

Cite the paper for mathematical results. For a calculation or formal proof inspection, cite the software separately and record the exact revision from `git rev-parse HEAD`. If reporting a comparison, also give the printed statement number and qualified Lean name. The [citation metadata](../CITATION.cff) identifies the software and records the manuscript as a related work.

```bibtex
@unpublished{QuPolarDegrees,
  author = {Qu, Yang},
  title  = {Sharp algebraic degrees of minimum polar areas and toric {Sasaki--Einstein} volumes},
  year   = {2026},
  note   = {Unpublished manuscript}
}

@misc{QuPolarVolumesLean,
  author = {Qu, Yang},
  title  = {{Polar Volumes Lean}},
  year   = {2026},
  howpublished = {Version 1.0.0. Zenodo},
  doi    = {10.5281/zenodo.25730492},
  url    = {https://doi.org/10.5281/zenodo.25730492}
}
```

The software example identifies the sources cited in the paper. For another release, use its own version and DOI. For an unreleased revision, give its commit and year.
