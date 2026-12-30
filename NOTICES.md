# Licensing and attribution

The [Apache License, Version 2.0](LICENSE) applies to the original Lean sources, scripts, configuration, workflow, documentation and illustrations in this distribution. The included components below retain their own licenses and credits. Academic citation is appreciated and is voluntary.

## Included materials

The [Excision subset](formalization/Excision/) contains 24 Lean modules from [Joël Riou’s Excision project](https://github.com/joelriou/excision/tree/02835fdc95a29a21498c623bc9c3da1b61128e0d), revision `02835fdc95a29a21498c623bc9c3da1b61128e0d`. It supports the topological arguments. The source headers and [Apache License, Version 2.0](formalization/Excision/LICENSE) are preserved, including the [topcat-model-category](https://github.com/joelriou/topcat-model-category) credit in [LebesgueNumber.lean](formalization/Excision/Topology/LebesgueNumber.lean#L20).

The [license beside the arithmetic programs](manuscript/scripts/LICENSE) applies to [verify.py](manuscript/scripts/verify.py) and [verify_c.py](manuscript/scripts/verify_c.py). Both programs retain their Apache-2.0 headers. Yang Qu’s `verify.py` credits the earlier four-diagram verifier from which it was adapted.

## Other sources and dependencies

The [Lake manifest](formalization/lake-manifest.json) identifies separately retrieved dependencies, including Mathlib, TauCeti and LeanPOLY. Their respective licenses apply. No downloaded packages or precompiled caches form part of this distribution.

The [paper](https://arxiv.org/abs/2612.46570) is a separate work. Its text and figures are outside the scope of the software licenses.
