# Proof architecture

[Paper edition](edition.md) · [Theorem correspondence](theorem-correspondence.md) · [Declaration index](declarations.md) · [Scope](formalization-scope.md)

The guiding question is what controls the arithmetic degree of a normalized toric volume. Rank alone fails already on explicit examples. The positive answer comes from a planar degree bound, a constrained construction that attains it, and a transfer in both directions between diagrams and metrics.

## Routes through the library

The arrows below indicate mathematical dependence. For the exact module graph, start at [SharpDegrees](../formalization/SharpDegrees.lean) for the original library. For the extension start with the [four terminal imports](../formalization/README.md) and follow their dependencies. The [building guide](../formalization/README.md) gives smaller starting targets.

```text
real fan geometry ──→ normalized rational function ──→ localized critical algebra
                              │                                  │
                              ├─→ generic incidence              ├─→ length bound
                              │         │                        └─→ equality test
                              │         ↓                                 │
                              │   scalar recovery and specialization      │
                              │         ↓                                 ↓
                              │   integral frame and bending ──→ simultaneous sharpness
                              ↓                                    │
                         likelihood comparison                     ↓
intrinsic metric ──→ polar slice and upper bound          realized examples
                            │                                      │
                            └────────→ fixed Betti extremum ←──────┘
                                               ↓
                                      Reeb coordinate and weight fields
```

The original 1,418 modules give the planar and toric arguments and examples. The 32 modules of Strengthening reuse 1,205 of them. Follow [the line restriction](theorem-correspondence.md#paper-proposition-3-4) to the [Reeb rank argument](theorem-correspondence.md#paper-lemma-9-6), or follow height control to [the shrinking sequence](theorem-correspondence.md#paper-corollary-12-2). A separate route leads from polygon optimization to [the determinant cubic](theorem-correspondence.md#paper-theorem-13-2).

## Why the rank question leads to a polygon

Start with [the explicit comparisons](../formalization/Results/PlusCompare.lean) and [their metric consequences](../formalization/Applications/Metrics.lean). The degrees at rank two are 2 and 3. At rank three they are 8 and 11. The latter pair also has the same vertex count. The arguments use measured volumes and orbit closures. [Results](../formalization/Results.lean) collects analytic and geometric foundations including regularity, local charts, continuation and the toric examples. For the rank calculation alone, see [realized_rank](../formalization/Results/GeneralRank.lean).

## The planar argument

1. [incidenceModel](../formalization/Results/Model.lean) gives the normalized chart, stationarity, positive directional curvature and boundary behavior. The indexing is cyclic. The origin is an auxiliary rational interior point. [CData](../formalization/RoundTwo/CData.lean) supplies algebraic presentation data.
2. For a fixed polygon, start with [polygon_bound](../formalization/R4/Main.lean). The universal argument controls common components and the loss at crossings, then inverts the excluded factors in [Valid](../formalization/R4/Valid.lean). The bound applies to length with multiplicity. [polygon_equality](../formalization/Equality/Main.lean) tests the value as an algebra generator. [Certificate](../formalization/Equality/Certificate.lean) records the rational quotient and inverse tests. [Loss](../formalization/Equality/Loss.lean) explains how evaluation can lower the degree again.
3. For a varying polygon, [the incidence ring](../formalization/Results/CoordinateRing.lean) and [scalar recovery](../formalization/RoundTwo/Scalar.lean) identify the generic extension. This step recovers coordinates by varying parameters. A rational specialization can behave differently. [Progressions](../formalization/Pilot/Arithmetic.lean) and [the specialization targets](../formalization/RoundTwoPlus/Targets.lean) supply arithmetic witnesses in the required real chamber.
4. [Sharp](../formalization/Sharp/Maximum.lean) imposes integral, primitive and corner constraints. A reversible frame lets independent parameters survive specialization. [Toric.Bend](../formalization/Toric/Bend.lean) also controls height for the character argument. Read [polygon_point_bound](../formalization/Point/Field.lean) and [point_maximum](../formalization/Point/Maximum.lean) together. The value field lies inside the point field. At a scalar maximum the dimensions force equality for that very witness.

[Wach](../formalization/Wach/R15_COMPARISON.lean) is a separate comparison of exponent families. The [data image](../formalization/Wach/R13_DATA_IMAGE.lean) and [classification](../formalization/Wach/R14_CLASSIFICATION.lean) explain why imposing data can change the critical count. Two short forwarding imports share the [area](../formalization/Wach/PolarArea.lean) and [cyclic](../formalization/Wach/Cyclic.lean) definitions with the planar proofs.

## From geometry to arithmetic and back

- **Upper bound.** [Geo.domain](../formalization/Geo/ForwardDomain.lean) identifies the geometric domain. [Local models and reduction](../formalization/Geo/Results.lean) lead to an intrinsic polyhedral cone. [The normalized minimum](../formalization/Extremal/Reeb.lean) and [the slice](../formalization/Extremal/Polygon.lean) convert volume to a polar minimum. The formal bound uses at most k + 3 facets. The printed argument uses equality from Proposition 9.1.
- **Attainment.** [Fwd.attainment](../formalization/Fwd/Forward.lean) goes from the constructed family to a measured metric. [Connectivity](../formalization/Fwd/Connectivity.lean) and [the Betti calculation](../formalization/Fwd/Betti.lean) use explicit charts and topology, including the [Excision](../formalization/Excision/) sources. [Extremal.extremality](../formalization/Extremal/Results.lean) joins the two directions. The bound at n = k + 3 becomes 2k² + k + 1.
- **Characters.** [Toric.Reeb](../formalization/Toric/Reeb.lean) keeps the cone, normalized volume and generator in one predicate. In the family basis the generator is (3x, 3y, 3). [Weights](../formalization/Toric/Weights.lean) proves existence of a generator. [Slopes](../formalization/Toric/Slope.lean) bounds exceptions. [Atoms](../formalization/Toric/Atoms.lean) tests decompositions on a face using a positive integral coordinate. [many_atoms](../formalization/Toric/Many.lean) joins these facts on a single link.

## Rank, small volumes and the determinant model

- [Rational lines](../formalization/Strengthening/Line.lean) reduce the point degree to a one-variable bound. [Orbit closure](../formalization/Strengthening/RankOrbit.lean) and [rational height frames](../formalization/Strengthening/Rank.lean) translate the bound to the link. Full rank separates lattice weights. Selecting those that generate the field still needs the exceptional-slope bound.
- [Height and the comparison triangle](../formalization/Strengthening/SmallTriangle.lean) fix the threshold before specialization. [Stabilizers](../formalization/Strengthening/SmallStabilizer.lean) and [facet normals](../formalization/Strengthening/RankCone.lean) identify the actual cone of the measured family. [SmallLink](../formalization/Strengthening/SmallLink.lean) selects the characters on that same level and gives the sequence. Section 12.3 uses the normals in the original lattice already identified by Proposition 9.5.
- [Coordinates](../formalization/Strengthening/Cells.lean) connect incident sides to vertex parameters. The [closed-chain form](../formalization/Strengthening/Cubic.lean) proves strict fiber optimality. [GlobalPolygon](../formalization/Strengthening/GlobalPolygon.lean) supplies the real minimum. [Toric](../formalization/Strengthening/Toric.lean) transports the two fields and the value in every corresponding chart. The physical application is conditional.

## Reading the sources

Names such as Results, RoundTwo, R4 and Pilot are stable import prefixes. The numbered identifiers in Wach refer to its internal sequence of lemmas. Bare modules such as [LinkTopology](../formalization/LinkTopology.lean) and [IntrinsicCone](../formalization/IntrinsicCone.lean) belong to the geometric development. [Applications](../formalization/Applications/) and [Volume](../formalization/Volume.lean) contain further clients of the mathematical interfaces. Some older comments record how a proof was generated, for instance in [BoundCRT](../formalization/Wach/BoundCRT.lean). The import graph and package configuration identify no external source generator or pre-existing project objects as inputs. See the [build evidence and its limits](reproducibility.md).
