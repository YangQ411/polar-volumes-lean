# Proof architecture

[Proof directory](../README.md#proof-directory) · [Paper edition](edition.md) · [Theorem correspondence](theorem-correspondence.md) · [Declaration index](declarations.md) · [Scope](formalization-scope.md)

Why can two rank-three links with second Betti number two have normalized volume degrees eight and eleven? The moment cone takes us to a polygon. A bound on the critical algebra controls the degree at its minimum. To reach the bound in the opposite direction, a lattice construction must first meet the geometric conditions for a smooth, simply connected link.

## Three ways to read the proofs

- **Follow a minimum.** [Theorem B](theorem-correspondence.md#paper-theorem-b) explains why a critical count can exceed the degree at the minimum. [Theorem A](theorem-correspondence.md#paper-theorem-a) realizes equality for the value and the point together. See [how to read the equality test](#reading-the-equality-test).
- **Follow a metric.** [Proposition 9.4](theorem-correspondence.md#paper-proposition-9-4) identifies the polar slice. [Theorem C](theorem-correspondence.md#paper-theorem-c) combines the volume and Reeb-field extrema with a separate rank argument. [Theorem 11.1](theorem-correspondence.md#paper-theorem-11-1) gives the comparison at fixed topology, with partial coverage.
- **Follow a character.** [Lemma 12.1](theorem-correspondence.md#paper-lemma-12-1) controls exceptional slopes. [Theorem D](theorem-correspondence.md#paper-theorem-d) constructs many generating weights on one small link. The [determinant maximum](theorem-correspondence.md#paper-theorem-13-2) and [toric scaling](theorem-correspondence.md#paper-corollary-13-3) connect the optimization problems. Section 14 needs separate physical assumptions.

[Read without installing Lean](reproducibility.md#reading) or [choose a verification route](../README.md#quick-start).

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

Start with [the explicit comparisons](../formalization/Results/PlusCompare.lean) and [their metric consequences](../formalization/Applications/Metrics.lean). The degrees at rank two are 2 and 3. At rank three they are 8 and 11. The latter pair also has the same vertex count. The arguments use measured volumes and orbit closures. [Results](../formalization/Results.lean) collects analytic and geometric foundations including regularity, local charts, continuation and the toric examples. For the rank calculation alone, see [realized_rank](../formalization/Results/GeneralRank.lean#L185).

## The planar argument

1. [incidenceModel](../formalization/Results/Model.lean#L140) gives the normalized chart, stationarity, positive directional curvature and boundary behavior. The indexing is cyclic. The origin is an auxiliary rational interior point. [CData](../formalization/RoundTwo/CData.lean#L10) supplies algebraic presentation data.
2. For a fixed polygon, start with [polygon_bound](../formalization/R4/Main.lean#L11). The universal argument controls common components and the loss at crossings, then inverts the excluded factors in [Valid](../formalization/R4/Valid.lean). The bound applies to length with multiplicity. [polygon_equality](../formalization/Equality/Main.lean#L23) tests the value as an algebra generator. [Certificate](../formalization/Equality/Certificate.lean#L24) records the rational quotient and inverse tests. [Loss](../formalization/Equality/Loss.lean) explains how evaluation can lower the degree again.
3. For a varying polygon, [the incidence ring](../formalization/Results/CoordinateRing.lean) and [scalar recovery](../formalization/RoundTwo/Scalar.lean) identify the generic extension. This step recovers coordinates by varying parameters. A rational specialization can behave differently. [Progressions](../formalization/Pilot/Arithmetic.lean) and [the specialization targets](../formalization/RoundTwoPlus/Targets.lean) supply arithmetic witnesses in the required real chamber.
4. [Sharp](../formalization/Sharp/Maximum.lean#L65) imposes integral, primitive and corner constraints. A reversible frame lets independent parameters survive specialization. [Toric.Bend](../formalization/Toric/Bend.lean) also controls height for the character argument. Read [polygon_point_bound](../formalization/Point/Field.lean#L85) and [point_maximum](../formalization/Point/Maximum.lean#L46) together. The value field lies inside the point field. At a scalar maximum the dimensions force equality for that very witness.

[Wach](../formalization/Wach/R15_COMPARISON.lean) is a separate comparison of exponent families. The [data image](../formalization/Wach/R13_DATA_IMAGE.lean) and [classification](../formalization/Wach/R14_CLASSIFICATION.lean) explain why imposing data can change the critical count. Two short forwarding imports share the [area](../formalization/Wach/PolarArea.lean) and [cyclic](../formalization/Wach/Cyclic.lean) definitions with the planar proofs.

## Reading the equality test

Open [`RoundFour.polygon_equality`](../formalization/Equality/Main.lean#L23). The first hypotheses describe a finite rational generating set, a hull with interior and its number of extreme points. The quantifiers over a cycle, an interior origin and compatible data `P` fix the presentation before the theorem evaluates at a minimum.

1. `Valid P` is the localized critical algebra. Its dimension includes multiplicities. The element `value P` belongs to this algebra. Evaluation sends it to the real minimum `V`.
2. Look at the last two equivalences before the proof. Here `d` is the degree of `V` over ℚ, `budget n` is B(n) and `F` is the characteristic polynomial for multiplication by the value. The first equivalence tests full length, the field condition and generation. The second tests full polynomial degree and irreducibility.
3. Open [`RoundFour.certificate_recovery`](../formalization/Equality/Certificate.lean#L138). Its first part supplies certificate data. Its second part identifies the polynomial from a multiplication matrix for any data satisfying the certificate. The effective search in [Proposition 5.5](theorem-correspondence.md#paper-proposition-5-5) still needs the printed argument.

The [selected certificate build](reproducibility.md#selected) includes the equality test. For all the components of B, including the point field, see [the complete list for B](theorem-correspondence.md#paper-theorem-b).

## From geometry to arithmetic and back

- **Upper bound.** [Geo.domain](../formalization/Geo/ForwardDomain.lean) identifies the geometric domain. [Local models and reduction](../formalization/Geo/Results.lean) lead to an intrinsic polyhedral cone. [The normalized minimum](../formalization/Extremal/Reeb.lean) and [the slice](../formalization/Extremal/Polygon.lean) convert volume to a polar minimum. The formal bound needs at most k + 3 facets. The exact count uses the topology argument in [Proposition 9.1](theorem-correspondence.md#paper-proposition-9-1).
- **Attainment.** [Fwd.attainment](../formalization/Fwd/Forward.lean#L27) goes from the constructed family to a measured metric. [Connectivity](../formalization/Fwd/Connectivity.lean) and [the Betti calculation](../formalization/Fwd/Betti.lean) use explicit charts and topology, including the [Excision](../formalization/Excision/) sources. [Extremal.extremality](../formalization/Extremal/Results.lean#L28) joins the two directions. The bound at n = k + 3 becomes 2k² + k + 1.
- **Characters.** [Toric.Competitor](../formalization/Toric/Reeb.lean#L18) keeps the cone, normalized volume and generator in one predicate. In the family basis the generator is (3x, 3y, 3). [Weights](../formalization/Toric/Weights.lean#L48) proves existence of a generator. [Slopes](../formalization/Toric/Slope.lean) bounds exceptions. [Atoms](../formalization/Toric/Atoms.lean) tests decompositions on a face using a positive integral coordinate. [many_atoms](../formalization/Toric/Many.lean#L41) joins these facts on a single link.

## Rank, small volumes and the determinant model

- [Rational lines](../formalization/Strengthening/Line.lean#L128) reduce the point degree to a one-variable bound. [Orbit closure](../formalization/Strengthening/RankOrbit.lean) and [rational height frames](../formalization/Strengthening/Rank.lean) translate the bound to the link. Compare [the bound for low rank](../formalization/Strengthening/Rank.lean#L71) and [the rank of maximizers](../formalization/Strengthening/Rank.lean#L100). Full rank separates lattice weights. Selecting those that generate the field still needs the exceptional-slope bound.
- [Height and the comparison triangle](../formalization/Strengthening/SmallTriangle.lean) fix the threshold before specialization. [Stabilizers](../formalization/Strengthening/SmallStabilizer.lean) and [facet normals](../formalization/Strengthening/RankCone.lean) identify the actual cone of the measured family. [The simultaneous construction](../formalization/Strengthening/SmallLink.lean#L97) selects distinct generating weights on that same level below the given cap. The preceding many-atoms result alone does not control the volume. Section 12.3 uses the normals in the original lattice already identified by Proposition 9.5.
- [Coordinates](../formalization/Strengthening/Cells.lean) connect incident sides to vertex parameters. The [closed-chain form](../formalization/Strengthening/Cubic.lean) proves strict fiber optimality. [GlobalPolygon](../formalization/Strengthening/GlobalPolygon.lean#L63) supplies the real minimum. [Toric](../formalization/Strengthening/Toric.lean) transports the two fields and the value in every corresponding chart. The physical application is conditional.

## Reading the sources

Names such as Results, RoundTwo, R4 and Pilot are stable import prefixes. The numbered identifiers in Wach refer to its internal sequence of lemmas. Bare modules such as [LinkTopology](../formalization/LinkTopology.lean) and [IntrinsicCone](../formalization/IntrinsicCone.lean) belong to the geometric development. [Applications](../formalization/Applications/) and [Volume](../formalization/Volume.lean) contain further clients of the mathematical interfaces. Some older comments record how a proof was generated, for instance in [BoundCRT](../formalization/Wach/BoundCRT.lean). The import graph and package configuration identify no external source generator or pre-existing project objects as inputs. See the [build evidence and its limits](reproducibility.md).
