# Theorem index

These 191 entry points include supporting tests as well as results used in the paper. Their order follows mathematical topics. Use the [correspondence](theorem-correspondence.md) for the precise scope of a printed statement. The [audit](../scripts/audit.py) checks each linked theorem and its defining module. Names containing numbers are Lean identifiers, independent of the numbering in the article.

## Incidence over the parameter field

- [`PolarVolumes.Incidence.incidenceModel`](../formalization/Results/Model.lean#L140)
- [`PolarVolumes.Incidence.incidenceIrreducibility`](../formalization/Results/CoordinateRing.lean#L176)
- [`PolarVolumes.Incidence.incidenceDimension`](../formalization/Results/CoordinateRing.lean#L250)
- [`PolarVolumes.Incidence.incidenceDominanceAndDensity`](../formalization/Results/MinimumDensity.lean#L155)
- [`PolarVolumes.Incidence.incidenceGenericFiniteness`](../formalization/Results/IncidenceFiber.lean#L66)
- [`PolarVolumes.Incidence.genericValueField`](../formalization/Results/GenericValue.lean#L118)

## Pentagon and hexagon minima

- [`PolarVolumes.PentagonGeometry.polygonData`](../formalization/Results/PentagonGeometry.lean#L130)
- [`PolarVolumes.PentagonExact.stationaryPoint`](../formalization/Results/PentagonExact.lean#L387)
- [`PolarVolumes.PentagonGeometry.polarMinimum`](../formalization/Results/PentagonGeometry.lean#L148)
- [`PolarVolumes.PentagonGeometry.minimumDegree`](../formalization/Results/PentagonGeometry.lean#L122)
- [`PolarVolumes.HexagonExact.polygonData`](../formalization/Results/HexagonExact.lean#L280)
- [`PolarVolumes.HexagonExact.stationaryPoint`](../formalization/Results/HexagonExact.lean#L245)
- [`PolarVolumes.HexagonExact.polarMinimum`](../formalization/Results/HexagonExact.lean#L336)
- [`PolarVolumes.HexagonExact.minimumDegree`](../formalization/Results/HexagonExact.lean#L312)

## Associated toric examples

- [`PolarVolumes.PentagonToric.toricCone`](../formalization/Results/Cone.lean#L63)
- [`PolarVolumes.PentagonToric.metricExistence`](../formalization/Results/PentagonMetric.lean#L36)
- [`PolarVolumes.PentagonToric.minimizingReeb`](../formalization/Results/PentagonMetric.lean#L48)
- [`PolarVolumes.PentagonToric.sphereRatio`](../formalization/Results/PentagonMetric.lean#L61)
- [`PolarVolumes.PentagonToric.closureRank`](../formalization/Results/PentagonMetric.lean#L84)
- [`PolarVolumes.PentagonToric.msyVerdict`](../formalization/Results/PentagonMetric.lean#L95)
- [`PolarVolumes.HexagonToric.toricCone`](../formalization/Results/Cone.lean#L81)
- [`PolarVolumes.HexagonToric.metricExistence`](../formalization/Results/HexagonMetric.lean#L49)
- [`PolarVolumes.HexagonToric.minimizingReeb`](../formalization/Results/HexagonMetric.lean#L61)
- [`PolarVolumes.HexagonToric.sphereRatio`](../formalization/Results/HexagonMetric.lean#L79)
- [`PolarVolumes.HexagonToric.closureRank`](../formalization/Results/HexagonMetric.lean#L104)
- [`PolarVolumes.HexagonToric.msyVerdict`](../formalization/Results/HexagonMetric.lean#L116)

## Quadratic and octic examples

- [`PolarVolumes.Plus.Quadratic.polygonData`](../formalization/Results/PlusQData.lean#L123)
- [`PolarVolumes.Plus.Quadratic.stationaryPoint`](../formalization/Results/PlusQExact.lean#L132)
- [`PolarVolumes.Plus.Quadratic.polarMinimum`](../formalization/Results/PlusQMinimum.lean#L7)
- [`PolarVolumes.Plus.Quadratic.minimumDegree`](../formalization/Results/PlusQField.lean#L133)
- [`PolarVolumes.Plus.Quadratic.metricExistence`](../formalization/Results/PlusQMetric.lean#L18)
- [`PolarVolumes.Plus.Quadratic.minimizingReeb`](../formalization/Results/PlusQMetric.lean#L39)
- [`PolarVolumes.Plus.Quadratic.sphereRatio`](../formalization/Results/PlusQMetric.lean#L47)
- [`PolarVolumes.Plus.Quadratic.closureRank`](../formalization/Results/PlusQMetric.lean#L54)
- [`PolarVolumes.Plus.Octic.polygonData`](../formalization/Results/PlusOData.lean#L124)
- [`PolarVolumes.Plus.Octic.stationaryPoint`](../formalization/Results/PlusOExact.lean#L83)
- [`PolarVolumes.Plus.Octic.polarMinimum`](../formalization/Results/PlusOMinimum.lean#L111)
- [`PolarVolumes.Plus.Octic.minimumDegree`](../formalization/Results/PlusOField.lean#L107)
- [`PolarVolumes.Plus.Octic.metricExistence`](../formalization/Results/PlusOMetric.lean#L18)
- [`PolarVolumes.Plus.Octic.minimizingReeb`](../formalization/Results/PlusOMetric.lean#L39)
- [`PolarVolumes.Plus.Octic.sphereRatio`](../formalization/Results/PlusOMetric.lean#L47)
- [`PolarVolumes.Plus.Octic.closureRank`](../formalization/Results/PlusOMetric.lean#L54)

## Rank comparisons

- [`PolarVolumes.Plus.rankTwo`](../formalization/Results/PlusCompare.lean#L30)
- [`PolarVolumes.Plus.rankThree`](../formalization/Results/PlusCompare.lean#L37)
- [`PolarVolumes.Plus.noDegreeLaw`](../formalization/Results/PlusCompare.lean#L56)
- [`PolarVolumes.Plus.noVertexLaw`](../formalization/Results/PlusCompare.lean#L64)

## Chambers and rational functions

- [`RoundTwo.Geometry.polygon`](../formalization/RoundTwo/Geometry.lean#L38)
- [`RoundTwo.Geometry.normalize`](../formalization/RoundTwo/Geometry.lean#L26)
- [`RoundTwo.Geometry.area`](../formalization/RoundTwo/Geometry.lean#L12)
- [`RoundTwo.Minimum.minimum`](../formalization/RoundTwo/Minimum.lean#L76)
- [`RoundTwo.Cyclic.cyclic_hom`](../formalization/RoundTwo/Cyclic.lean#L110)
- [`RoundTwo.Cyclic.degree_F`](../formalization/RoundTwo/CyclicDegree.lean#L171)
- [`RoundTwo.Geometry.crossings`](../formalization/RoundTwo/Geometry.lean#L73)
- [`RoundTwo.Cyclic.restriction_dvd`](../formalization/RoundTwo/CyclicRestriction.lean#L62)
- [`RoundTwo.Clearing.derivative_quotient`](../formalization/RoundTwo/ClearingDifferential.lean#L80)
- [`RoundTwo.Clearing.universal_natural`](../formalization/RoundTwo/ClearingParameters.lean#L61)
- [`RoundTwo.Examples.exceptional`](../formalization/RoundTwo/Examples.lean#L104)

## Intersection counts and scalar bounds

- [`RoundTwo.Rank.finrank_S`](../formalization/RoundTwo/RankForms.lean#L55)
- [`RoundTwo.Rank.multiples_inf`](../formalization/RoundTwo/Rank.lean#L88)
- [`RoundTwo.Rank.finrank_Q`](../formalization/RoundTwo/Rank.lean#L117)
- [`RoundTwo.Jets.R8c_JET`](../formalization/RoundTwo/JetsCharts.lean#L163)
- [`RoundTwo.Jets.R8c_INTERP`](../formalization/RoundTwo/JetsInterpolation.lean#L186)
- [`RoundTwo.Residual.crossing_dimension`](../formalization/RoundTwo/Residual.lean#L162)
- [`RoundTwo.Boundary.R6a_BOUNDARY`](../formalization/RoundTwo/Boundary.lean#L57)
- [`RoundTwo.Lengths.R6b_LENGTH`](../formalization/RoundTwo/Lengths.lean#L9)
- [`RoundTwo.Lengths.R6b_VALID`](../formalization/RoundTwo/Lengths.lean#L12)
- [`RoundTwo.Fiber.R6c_REDUCED`](../formalization/RoundTwo/Fiber.lean#L10)
- [`RoundTwo.Scalar.R7_SCALAR`](../formalization/RoundTwo/Scalar.lean#L9)
- [`RoundTwo.Scalar.R7_OPEN`](../formalization/RoundTwo/Scalar.lean#L12)
- [`RoundTwo.Common.R8b_COMMON`](../formalization/RoundTwo/Common.lean#L52)
- [`RoundTwo.Loss.R8c_LOSS`](../formalization/RoundTwo/Loss.lean#L9)
- [`RoundTwo.Bound.R8d_BOUND`](../formalization/RoundTwo/Bound.lean#L21)

## Small cases and transfer

- [`RoundTwo.Triangle.R9a_TRI`](../formalization/RoundTwo/Triangle.lean#L63)
- [`RoundTwo.Quadrilateral.R9a_QUAD`](../formalization/RoundTwo/Quadrilateral.lean#L16)
- [`RoundTwo.Pentagon.R9a_PENT`](../formalization/RoundTwo/Pentagon.lean#L19)
- [`RoundTwo.Transfer.R9b_SCALE`](../formalization/RoundTwo/Transfer.lean#L63)
- [`RoundTwo.Cut.R9b_CUT`](../formalization/RoundTwo/Cut.lean#L88)
- [`RoundTwo.Link.R9b_LINK`](../formalization/RoundTwo/Link.lean#L68)

## Rational specialization

- [`RoundTwoPlus.primitiveLift`](../formalization/RoundTwoPlus/Primitive.lean#L16)
- [`RoundTwoPlus.descent`](../formalization/RoundTwoPlus/Incidence.lean#L12)
- [`RoundTwoPlus.evaluate`](../formalization/RoundTwoPlus/Incidence.lean#L31)
- [`RoundTwoPlus.scalar`](../formalization/RoundTwoPlus/Scalar.lean#L38)
- [`RoundTwoPlus.specialize`](../formalization/RoundTwoPlus/Specialization.lean#L25)
- [`RoundTwoPlus.rootDegree`](../formalization/RoundTwoPlus/Specialization.lean#L38)
- [`RoundTwoPlus.rationalRealization`](../formalization/RoundTwoPlus/Targets.lean#L10)
- [`RoundTwoPlus.latticeScaling`](../formalization/RoundTwoPlus/Targets.lean#L23)
- [`RoundTwoPlus.maximum`](../formalization/RoundTwoPlus/Targets.lean#L61)
- [`RoundTwoPlus.density`](../formalization/RoundTwoPlus/Targets.lean#L83)

## Wachspress systems

- [`Wach.R13_MODEL`](../formalization/Wach/R13_MODEL.lean#L201)
- [`Wach.R13_COORDINATES`](../formalization/Wach/R13_COORDINATES.lean#L184)
- [`Wach.R13_PRECISION`](../formalization/Wach/R13_PRECISION.lean#L122)
- [`Wach.R13_STATISTICAL_OPEN`](../formalization/Wach/R13_STATISTICAL_OPEN.lean#L80)
- [`Wach.R13_LIKELIHOOD`](../formalization/Wach/R13_LIKELIHOOD.lean#L39)
- [`Wach.R13_WEIGHTS`](../formalization/Wach/R13_WEIGHTS.lean#L111)
- [`Wach.R13_DATA_IMAGE`](../formalization/Wach/R13_DATA_IMAGE.lean#L230)

## Quadrilateral likelihood equations

- [`Wach.R14_QUADRIC`](../formalization/Wach/R14_QUADRIC.lean#L31)
- [`Wach.R14_DOMINANCE`](../formalization/Wach/R14_DOMINANCE.lean#L82)
- [`Wach.R14_SCORE`](../formalization/Wach/R14_SCORE.lean#L137)
- [`Wach.R14_GENERIC`](../formalization/Wach/R14_GENERIC.lean#L106)
- [`Wach.R14_DEGREE_TWO`](../formalization/Wach/R14_DEGREE_TWO.lean#L19)
- [`Wach.R14_PARALLEL`](../formalization/Wach/R14_PARALLEL.lean#L13)
- [`Wach.R14_CLASSIFICATION`](../formalization/Wach/R14_CLASSIFICATION.lean#L60)
- [`Wach.R14_WITNESS`](../formalization/Wach/R14_WITNESS.lean#L49)

## Comparing the three exponent families

- [`Wach.R15_IMAGE`](../formalization/Wach/R15_IMAGE.lean#L73)
- [`Wach.R15_EXCEPTIONAL`](../formalization/Wach/R15_EXCEPTIONAL.lean#L96)
- [`Wach.R15_RESONANCE`](../formalization/Wach/R15_RESONANCE.lean#L38)
- [`Wach.R15_LOCAL`](../formalization/Wach/R15_LOCAL.lean#L75)
- [`Wach.R15_BOUNDARY`](../formalization/Wach/R15_BOUNDARY.lean#L112)
- [`Wach.R15_COMPARISON`](../formalization/Wach/R15_COMPARISON.lean#L26)
- [`Wach.R15_COUNTEREXAMPLE`](../formalization/Wach/R15_COUNTEREXAMPLE.lean#L81)

## Integral frames and constrained attainment

- [`Sharp.frameInverse`](../formalization/Sharp/Recovery.lean#L19)
- [`Sharp.frameEquiv`](../formalization/Sharp/Recovery.lean#L22)
- [`Sharp.scalarLift`](../formalization/Sharp/Recovery.lean#L26)
- [`Sharp.progression`](../formalization/Sharp/Recovery.lean#L33)
- [`Sharp.B1`](../formalization/Sharp/Chain.lean#L56)
- [`Sharp.anchored`](../formalization/Sharp/Anchored.lean#L7)
- [`Sharp.chainHull`](../formalization/Sharp/Chamber.lean#L85)
- [`Sharp.chamber`](../formalization/Sharp/Chamber.lean#L107)
- [`Sharp.C1`](../formalization/Sharp/Covariance.lean#L146)
- [`Sharp.minimizing`](../formalization/Sharp/Maximum.lean#L52)
- [`Sharp.attainment`](../formalization/Sharp/Maximum.lean#L65)
- [`Sharp.unitMaximum`](../formalization/Sharp/Maximum.lean#L80)
- [`Sharp.primitiveMaximum`](../formalization/Sharp/Maximum.lean#L87)

## From diagrams to metrics

- [`Fwd.coneDictionary`](../formalization/Fwd/Intrinsic.lean#L136)
- [`Fwd.Small.openCover`](../formalization/Fwd/SmallCover.lean#L45)
- [`Fwd.initial`](../formalization/Fwd/Initial.lean#L12)
- [`Fwd.quadTopology`](../formalization/Fwd/QuadTopology.lean#L30)
- [`Fwd.gramTransport`](../formalization/Fwd/Measure.lean#L115)
- [`Fwd.quadIntrinsic`](../formalization/Fwd/Quad.lean#L13)
- [`Fwd.select`](../formalization/Fwd/Fan.lean#L14)
- [`Fwd.goodFan`](../formalization/Fwd/Cone.lean#L100)
- [`Fwd.atlas`](../formalization/Fwd/Atlas.lean#L15)
- [`Fwd.realize`](../formalization/Fwd/Metric.lean#L26)
- [`Fwd.simplyConnected`](../formalization/Fwd/Connectivity.lean#L69)
- [`Fwd.betti`](../formalization/Fwd/Betti.lean#L71)
- [`Fwd.volume`](../formalization/Fwd/Volume.lean#L19)
- [`Fwd.degree`](../formalization/Fwd/Degree.lean#L19)
- [`Fwd.attainment`](../formalization/Fwd/Forward.lean#L27)

## Local models and the intrinsic cone

- [`Geo.domain`](../formalization/Geo/ForwardDomain.lean#L194)
- [`Geo.measure`](../formalization/Geo/Volume.lean#L230)
- [`Geo.hamiltonian`](../formalization/Geo/Hamiltonian.lean#L16)
- [`Geo.ranks`](../formalization/Geo/Atlas.lean#L18)
- [`Geo.freeModel`](../formalization/Geo/Free.lean#L21)
- [`Geo.sideModel`](../formalization/Geo/Side.lean#L21)
- [`Geo.cornerModel`](../formalization/Geo/Corner.lean#L23)
- [`Geo.allLocal`](../formalization/Geo/Atlas.lean#L55)
- [`Geo.globalMoment`](../formalization/Geo/Geometry.lean#L21)
- [`Geo.cone`](../formalization/Geo/Geometry.lean#L34)
- [`Geo.facets`](../formalization/Geo/Geometry.lean#L46)
- [`Geo.strata`](../formalization/Geo/Geometry.lean#L67)
- [`Geo.witness`](../formalization/Geo/ForwardWitness.lean#L51)
- [`Geo.reduction`](../formalization/Geo/Results.lean#L57)
- [`Geo.consume`](../formalization/Geo/Output.lean#L33)

## Volume, topology and extrema

- [`Extremal.height`](../formalization/Extremal/Trace.lean#L61)
- [`Extremal.topology`](../formalization/Extremal/Topology.lean#L23)
- [`Extremal.pushforward`](../formalization/Extremal/Measure.lean#L70)
- [`Extremal.minimum`](../formalization/Extremal/Reeb.lean#L24)
- [`Extremal.polygon`](../formalization/Extremal/Polygon.lean#L55)
- [`Extremal.extremality`](../formalization/Extremal/Results.lean#L28)

## Critical algebra and point fields

- [`RoundFour.polygon_bound`](../formalization/R4/Main.lean#L11)
- [`RoundFour.polygon_equality`](../formalization/Equality/Main.lean#L23)
- [`RoundFour.certificate_recovery`](../formalization/Equality/Certificate.lean#L138)
- [`RoundFour.polygon_point_bound`](../formalization/Point/Field.lean#L85)
- [`RoundFour.point_maximum`](../formalization/Point/Maximum.lean#L46)

## Reeb fields and characters

- [`Toric.reeb_maximum`](../formalization/Toric/Reeb.lean#L144)
- [`Toric.weight_maximum`](../formalization/Toric/Weights.lean#L48)
- [`Toric.many_atoms`](../formalization/Toric/Many.lean#L41)

## A rational line through the minimizing point

- [`Strengthening.I1_field`](../formalization/Strengthening/Line.lean#L11)
- [`Strengthening.I1_gradient`](../formalization/Strengthening/Line.lean#L48)
- [`Strengthening.I1_eliminant`](../formalization/Strengthening/Line.lean#L77)
- [`Strengthening.I1`](../formalization/Strengthening/Line.lean#L128)

## Orbit closure, rank and arithmetic extremality

- [`Strengthening.I2_orbit`](../formalization/Strengthening/Rank.lean#L25)
- [`Strengthening.I2_frame`](../formalization/Strengthening/Rank.lean#L34)
- [`Strengthening.I2_low`](../formalization/Strengthening/Rank.lean#L71)
- [`Strengthening.I2_max`](../formalization/Strengthening/Rank.lean#L100)
- [`Strengthening.I2_weights`](../formalization/Strengthening/Rank.lean#L44)

## Small extremal volumes and generating weights

- [`Strengthening.I3_triangle`](../formalization/Strengthening/SmallTriangle.lean#L69)
- [`Strengthening.I3_height`](../formalization/Strengthening/SmallTriangle.lean#L122)
- [`Strengthening.I3_lattice`](../formalization/Strengthening/SmallLink.lean#L34)
- [`Strengthening.I3`](../formalization/Strengthening/SmallLink.lean#L97)
- [`Strengthening.I3_sequence`](../formalization/Strengthening/SmallLink.lean#L104)

## Wachspress coordinates, transport and fields

- [`Strengthening.II1_formula`](../formalization/Strengthening/Cells.lean#L209)
- [`Strengthening.II1_covariance`](../formalization/Strengthening/CellsCov.lean#L8)
- [`Strengthening.II1_fields`](../formalization/Strengthening/Cells.lean#L261)

## The determinant cubic and the toric formulas

- [`Strengthening.II2_chain`](../formalization/Strengthening/Cubic.lean#L28)
- [`Strengthening.II2_index`](../formalization/Strengthening/Cubic.lean#L107)
- [`Strengthening.II2_mass`](../formalization/Strengthening/Cubic.lean#L200)
- [`Strengthening.II2_fiber`](../formalization/Strengthening/Cubic.lean#L224)
- [`Strengthening.II2_global`](../formalization/Strengthening/GlobalBase.lean#L147)
- [`Strengthening.II2_fields`](../formalization/Strengthening/Global.lean#L63)
- [`Strengthening.II2_toric`](../formalization/Strengthening/Toric.lean#L120)
