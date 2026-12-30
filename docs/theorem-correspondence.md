# From the paper to Lean

[Proof directory](../README.md#proof-directory) · [Coverage](formalization-scope.md) · [Proof architecture](proof-architecture.md) · [Declaration index](declarations.md) · [Verification](reproducibility.md)

Find a printed number, subject or LaTeX label in the [paper](https://arxiv.org/abs/2612.46570). Open a statement for the assumptions and the correspondence, then a qualified name for a source line. To find the same line in an editor, search for the last part of the name within the indicated file.

## Find a statement

The four principal theorems have **collective** coverage. Each uses several formal results with the identifications given below. The classification applies to the entire printed statement. See [what each classification means](formalization-scope.md).

[Theorem A](#paper-theorem-a) · [Theorem B](#paper-theorem-b) · [Theorem C](#paper-theorem-c) · [Theorem D](#paper-theorem-d) · [Cubic optimization](#paper-theorem-13-2) · [Examples](#examples) · [Build choices](#build-choices)

| Statement | Subject | Page | Coverage |
| --- | --- | ---: | --- |
| [Theorem A](#paper-theorem-a) | Sharp polar degrees | 5 | Collective |
| [Theorem B](#paper-theorem-b) | Length and equality | 7 | Collective |
| [Theorem C](#paper-theorem-c) | Sharp degrees and Reeb rank | 6 | Collective |
| [Theorem D](#paper-theorem-d) | Characters on extremal links | 8 | Collective |
| [Proposition 3.1](#paper-proposition-3-1) | Strict chambers and reconstruction | 12 | Collective |
| [Lemma 3.2](#paper-lemma-3-2) | Interior minimizer and stationarity | 13 | Collective |
| [Lemma 3.3](#paper-lemma-3-3) | Homogeneous numerator and apex | 14 | Collective |
| [Proposition 3.4](#paper-proposition-3-4) | Rational-line restriction | 15 | Full |
| [Theorem 4.1](#paper-theorem-4-1) | Length for every presentation | 16 | Collective |
| [Lemma 4.2](#paper-lemma-4-2) | Local ideals at crossings | 17 | Partial |
| [Lemma 4.3](#paper-lemma-4-3) | Common factors of the derivatives | 18 | Collective |
| [Lemma 4.4](#paper-lemma-4-4) | Kernel of restriction to crossing jets | 19 | Collective |
| [Proposition 5.1](#paper-proposition-5-1) | Image of minimum evaluation | 21 | Collective |
| [Proposition 5.2](#paper-proposition-5-2) | Equivalent tests for equality | 22 | Full |
| [Proposition 5.3](#paper-proposition-5-3) | Defects in scalar degree | 22 | Collective |
| [Proposition 5.5](#paper-proposition-5-5) | Finite rational certificate | 24 | Partial |
| [Theorem 6.1](#paper-theorem-6-1) | The area generates the generic critical field | 25 | Collective |
| [Lemma 6.2](#paper-lemma-6-2) | Generic boundary conditions | 25 | Full |
| [Proposition 6.3](#paper-proposition-6-3) | Generic valid length | 26 | Collective |
| [Lemma 7.1](#paper-lemma-7-1) | Specialization on a progression | 30 | Partial |
| [Proposition 7.2](#paper-proposition-7-2) | Density and scalar attainment | 32 | Collective |
| [Theorem 8.1](#paper-theorem-8-1) | Full degree with a prescribed corner and height | 32 | Collective |
| [Lemma 8.2](#paper-lemma-8-2) | Bending an integral chain | 33 | Collective |
| [Lemma 8.3](#paper-lemma-8-3) | The frame chamber | 34 | Collective |
| [Proposition 8.4](#paper-proposition-8-4) | Invertible rational substitution | 35 | Full |
| [Proposition 9.1](#paper-proposition-9-1) | Intrinsic facets and topology | 36 | Partial |
| [Lemma 9.2](#paper-lemma-9-2) | Height and mean identity | 37 | Collective |
| [Lemma 9.3](#paper-lemma-9-3) | Radial and angular volume | 38 | Collective |
| [Proposition 9.4](#paper-proposition-9-4) | The polar slice | 39 | Collective |
| [Proposition 9.5](#paper-proposition-9-5) | Realization from diagrams | 40 | Partial |
| [Lemma 9.6](#paper-lemma-9-6) | Rank of the Reeb closure | 42 | Collective |
| [Theorem 11.1](#paper-theorem-11-1) | Comparisons on fixed manifolds | 43 | Partial |
| [Lemma 12.1](#paper-lemma-12-1) | Exceptional slopes | 45 | Full |
| [Corollary 12.2](#paper-corollary-12-2) | Shrinking extremal volumes | 47 | Full |
| [Proposition 13.1](#paper-proposition-13-1) | Barycentric parameters | 48 | Collective |
| [Theorem 13.2](#paper-theorem-13-2) | Fiber and global maxima | 49 | Collective |
| [Corollary 13.3](#paper-corollary-13-3) | Toric scaling | 50 | Full |
| [Lemma A.1](#paper-lemma-a-1) | Two tests for a power basis | 55 | Conventional |
| [Lemma C.1](#paper-lemma-c-1) | Data image and alternating kernel | 63 | Collective |
| [Theorem C.2](#paper-theorem-c-2) | Quadrilateral likelihood | 65 | Collective |
| [Theorem C.3](#paper-theorem-c-3) | Comparison of exponent families | 66 | Full |
| [Lemma D.1](#paper-lemma-d-1) | The negative subspace | 71 | Full |

## Build choices

All source links can be read without Lean. To compile, choose a [selected component](reproducibility.md#selected) or a [clean complete build](reproducibility.md#complete) before starting. After [setup](reproducibility.md#setup), run the indicated command in `formalization/`. A suggested selection includes the modules defining the named declarations in that entry. It can also include many dependencies. Some combinations are inferred from imports and have no separate timing.

For six entries, the standard thirteen targets together miss a module needed for the full list of names. Those entries recommend the default build of both libraries. A successful build still leaves the interpretation and any conventional steps to the reader.

## Principal results

<a name="paper-theorem-a"></a>

### Theorem A · Sharp polar degrees

**Collective** · p. 5 · `thm:A`

Let P be a rational convex polygon with interior and n ≥ 3 extreme vertices. Its minimum polar area is positive and its unique minimizer is the Santaló point. The minimum generates a subfield of the joint coordinate field of that point. The point field degree over ℚ is at most the length of the localized critical algebra, which is at most B(n) = 2n² − 11n + 16.

**Attainment.** One lattice polygon with primitive edges and successive vertices (0,1), (0,0), (1,0) realizes both maxima across all four classes in §1.1. At every maximum of the scalar degree the two fields coincide. For n = 3 the anchor triangle has minimum 27/2 and both degrees one.

[`RoundTwo.Bound.R8d_BOUND`](../formalization/RoundTwo/Bound.lean#L21) · [`RoundFour.polygon_bound`](../formalization/R4/Main.lean#L11) · [`RoundFour.polygon_point_bound`](../formalization/Point/Field.lean#L85) · [`RoundFour.point_maximum`](../formalization/Point/Maximum.lean#L46) · [`Sharp.attainment`](../formalization/Sharp/Maximum.lean#L65) · [`Sharp.unitMaximum`](../formalization/Sharp/Maximum.lean#L80) · [`Sharp.primitiveMaximum`](../formalization/Sharp/Maximum.lean#L87) · [`Sharp.anchors`](../formalization/Sharp/Domain.lean#L31) · [`RoundFour.Simultaneous`](../formalization/Point/Maximum.lean#L14)

[Selected build](reproducibility.md#selected) · `lake build +Point.Maximum:olean`

<a name="paper-theorem-b"></a>

### Theorem B · Length and equality

**Collective** · p. 7 · `thm:B`

Fix the cyclic order, rational interior origin and presentation of §1.3. The entire localized critical algebra has length at most B(n), counting multiplicities. Evaluation at the translated minimizer has image the point field and sends the distinguished value to the minimum.

**Equality.** The minimum has degree B(n) exactly when the algebra is a field of length B(n) generated by the value. Equivalently, the characteristic polynomial of multiplication by the value is irreducible over ℚ and has degree B(n). A finite rational certificate recovers this polynomial without choosing the minimizer. See [Proposition 5.5](#paper-proposition-5-5) for the scope of the search procedure.

[`RoundFour.polygon_bound`](../formalization/R4/Main.lean#L11) · [`RoundFour.polygon_equality`](../formalization/Equality/Main.lean#L23) · [`RoundFour.certificate_recovery`](../formalization/Equality/Certificate.lean#L138) · [`RoundFour.polygon_point_bound`](../formalization/Point/Field.lean#L85) · [`RoundTwo.CData`](../formalization/RoundTwo/CData.lean#L10) · [`RoundFour.Certificate`](../formalization/Equality/Certificate.lean#L24)

[Selected build](reproducibility.md#selected) · `lake build +Point.Maximum:olean +Equality.Certificate:olean`

For the certificate alone, build `Equality.Certificate` and [inspect its type and axioms](reproducibility.md#audit).

<a name="paper-theorem-c"></a>

### Theorem C · Sharp degrees and Reeb rank

**Collective** · p. 6 · `thm:C`

Consider the compact simply connected toric Sasaki–Einstein five-manifolds of §1.2 with Ric = 4g, an effective structure-preserving three-torus containing the Reeb flow and second Betti number k ≥ 0. The field generated by v = Vol/π³ lies in the Reeb coordinate field, which is independent of the integral torus basis. The maximum degrees over ℚ are both D(k) = 2k² + k + 1 and occur together. A maximum of the degree of v forces equality of the two fields.

The formal upper bound uses a facet inequality. The printed proof uses the exact count k + 3 from the topology argument in [Proposition 9.1](#paper-proposition-9-1). For the realizing family and the limits of the general realization statement, see [Proposition 9.5](#paper-proposition-9-5).

[`Extremal.extremality`](../formalization/Extremal/Results.lean#L28) · [`Toric.reeb_maximum`](../formalization/Toric/Reeb.lean#L144) · [`Toric.Competitor`](../formalization/Toric/Reeb.lean#L18) · [`Toric.reebField`](../formalization/Toric/Frame.lean#L12) · [`Fwd.Round.round`](../formalization/Fwd/RoundReal.lean#L121)

**Rank.** Rank one gives degree one for both fields, and k = 0 forces rank one. The sphere realizes that case. For k ≥ 1, rank at most two bounds both degrees by 2k + 1. Either maximum then forces rank three, where both maxima still occur together. Compare the orbit and rational-frame identifications with the low-rank estimate and the separate full-rank conclusion.

[`Strengthening.I2_orbit`](../formalization/Strengthening/Rank.lean#L25) · [`Strengthening.I2_frame`](../formalization/Strengthening/Rank.lean#L34) · [`Strengthening.I2_low`](../formalization/Strengthening/Rank.lean#L71) · [`Strengthening.I2_max`](../formalization/Strengthening/Rank.lean#L100)

[Complete build](reproducibility.md#complete) · `lake build`. The thirteen-target selection omits `Fwd.RoundReal`. For the rank argument alone, use `lake build +Strengthening.Rank:olean`.

<a name="paper-theorem-d"></a>

### Theorem D · Characters on extremal links

**Collective** · p. 8 · `thm:D`

On every cone in Theorem C, a regular character with nonzero exponent has positive weight in the Reeb field. Regular exponents include the boundary. Some weight generates this field on each cone. The maximum weight degree over all such pairs for fixed k is D(k). At rank three the weight map is injective on the entire character lattice.

**One link under a volume cap.** Given integers k, h ≥ 1 and any ε > 0, one rank-three link with second Betti number k and 0 < v < ε carries at least h indecomposable regular characters with pairwise distinct weights. Each weight generates both the Reeb field and ℚ(v), of degree D(k). The link can depend on the requested count and cap. The argument uses the height threshold before specialization, the triangle comparison and recovery of the primitive normals on the same measured level. The earlier `many_atoms` result alone has no cap.

[`Strengthening.I2_weights`](../formalization/Strengthening/Rank.lean#L44) · [`Strengthening.I3_triangle`](../formalization/Strengthening/SmallTriangle.lean#L69) · [`Strengthening.I3_height`](../formalization/Strengthening/SmallTriangle.lean#L122) · [`Strengthening.I3_lattice`](../formalization/Strengthening/SmallLink.lean#L34) · [`Strengthening.I3`](../formalization/Strengthening/SmallLink.lean#L97)

[`Toric.reeb_maximum`](../formalization/Toric/Reeb.lean#L144) · [`Toric.weight_maximum`](../formalization/Toric/Weights.lean#L48) · [`Toric.many_atoms`](../formalization/Toric/Many.lean#L41) · [`Toric.regular`](../formalization/Toric/Character.lean#L10) · [`Toric.atom`](../formalization/Toric/Atoms.lean#L16) · [`Toric.direction_field`](../formalization/Toric/Many.lean#L20)

[Back to the index](#find-a-statement)

[Complete build](reproducibility.md#complete) · `lake build`. The thirteen-target selection omits `Toric.Weights`. For the capped construction, use `lake build +Strengthening.SmallLink:olean`.

## Chambers and minimization

<a name="paper-proposition-3-1"></a>

### Proposition 3.1 · Strict chambers and reconstruction

**Collective** · p. 12 · `prop:strict-chamber`

Read the two directions separately. The active supports, signs and slack at a common vertex give strict turns. Realization reconstructs the polygon, with rational vertices for rational parameters.

[`RoundTwo.DChamber.realize`](../formalization/RoundTwo/DChamber.lean#L68) · [`RoundTwo.DChamber.exposed_side`](../formalization/RoundTwo/DChamber.lean#L22) · [`RoundTwo.Lines.endpoints`](../formalization/RoundTwo/Lines.lean#L16) · [`RoundTwo.Lines.adjacent`](../formalization/RoundTwo/Lines.lean#L27) · [`RoundTwo.Lines.general`](../formalization/RoundTwo/Lines.lean#L64) · [`Sharp.dual_identity`](../formalization/Sharp/Chamber.lean#L23) · [`RoundTwoPlus.rationalVertices`](../formalization/RoundTwoPlus/Realization.lean#L29)

[Selected build](reproducibility.md#selected) · `lake build +Sharp.Maximum:olean`

<a name="paper-lemma-3-2"></a>

### Lemma 3.2 · Interior minimizer and stationarity

**Collective** · p. 13 · `lem:polar-minimum`

The directional second derivative is a positive sum, giving strict convexity on segments. Boundary divergence and the stationary equations apply in the chart translated by the chosen origin.

[`PolarVolumes.Incidence.incidenceModel`](../formalization/Results/Model.lean#L140) · [`RoundTwo.Minimum.minimum`](../formalization/RoundTwo/Minimum.lean#L76)

[Selected build](reproducibility.md#selected) · `lake build +Equality.Certificate:olean`

<a name="paper-lemma-3-3"></a>

### Lemma 3.3 · Homogeneous numerator and apex

**Collective** · p. 14 · `lem:apex`

Combine homogeneity, independence of the auxiliary apex and restriction to a support. The line coefficient includes the factor one half.

[`RoundTwo.Cyclic.cyclic_hom`](../formalization/RoundTwo/Cyclic.lean#L110) · [`RoundTwo.Cyclic.homogeneous_Nh`](../formalization/RoundTwo/CyclicDegree.lean#L149) · [`RoundTwo.Cyclic.apex_independent`](../formalization/RoundTwo/CyclicRestriction.lean#L45) · [`RoundTwo.Cyclic.restriction_dvd`](../formalization/RoundTwo/CyclicRestriction.lean#L62)

[Selected build](reproducibility.md#selected) · `lake build +Equality.Certificate:olean`

<a name="paper-proposition-3-4"></a>

### Proposition 3.4 · Rational-line restriction

**Full** · p. 15 · `prop:line`

The finite rational hull may have redundant generators. Use the actual interior minimum, at least four extreme points and dependence with 1. The other three declarations cover parameter recovery, nonvanishing and degree cancellation.

[`Strengthening.I1`](../formalization/Strengthening/Line.lean#L128) · [`Strengthening.I1_field`](../formalization/Strengthening/Line.lean#L11) · [`Strengthening.I1_gradient`](../formalization/Strengthening/Line.lean#L48) · [`Strengthening.I1_eliminant`](../formalization/Strengthening/Line.lean#L77)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Strengthening.Line:olean`

## Uniform length

<a name="paper-theorem-4-1"></a>

### Theorem 4.1 · Length for every presentation

**Collective** · p. 16 · `thm:uniform-length`

The full localization has the universal upper bound. Nonzero unital evaluation at the real minimum gives the lower bound, even when critical values coincide.

[`RoundFour.polygon_bound`](../formalization/R4/Main.lean#L11) · [`RoundFour.polygon_point_bound`](../formalization/Point/Field.lean#L85)

[Selected build](reproducibility.md#selected) · `lake build +Point.Maximum:olean`

<a name="paper-lemma-4-2"></a>

### Lemma 4.2 · Local ideals at crossings

**Partial** · p. 17 · `lem:crossing-ideal`

The two ideal certificates and leading terms are formal. The packaged length lemma assumes General, which excludes unrelated parallel pairs. The printed extension to any finite crossing uses dehomogenization and inversion of local units.

[`RoundTwo.DNode.linear_cert`](../formalization/RoundTwo/DNodeMatrix.lean#L49) · [`RoundTwo.DNode.quadratic_cert`](../formalization/RoundTwo/DNodeMatrix.lean#L63) · [`RoundTwo.Nodes.adjacent_initial`](../formalization/RoundTwo/NodesInitial.lean#L49) · [`RoundTwo.Nodes.nonadjacent_initial`](../formalization/RoundTwo/NodesInitial.lean#L63) · [`RoundTwo.DNode.local_length`](../formalization/RoundTwo/DNodeLocal.lean#L80)

[Complete build](reproducibility.md#complete) · `lake build`. The thirteen-target selection omits `RoundTwo.NodesInitial`.

<a name="paper-lemma-4-3"></a>

### Lemma 4.3 · Common factors of the derivatives

**Collective** · p. 18 · `lem:gradient-gcd`

The numerator order bound and the reduced pair control the factor at infinity. The inequality in the abstract reduced data alone would be insufficient.

[`RoundTwo.Common.N_order`](../formalization/RoundTwo/CommonEuler.lean#L35) · [`RoundTwo.Common.reduce_pair`](../formalization/RoundTwo/Common.lean#L32) · [`RoundTwo.Common.R8b_COMMON`](../formalization/RoundTwo/Common.lean#L52)

[Selected build](reproducibility.md#selected) · `lake build +Equality.Certificate:olean`

<a name="paper-lemma-4-4"></a>

### Lemma 4.4 · Kernel of restriction to crossing jets

**Collective** · p. 19 · `lem:residual-kernel`

The loss estimate supplies a surjection and a kernel budget. Squared denominator multiples and crossing classes account for the residual contribution.

[`RoundTwo.Loss.R8c_LOSS`](../formalization/RoundTwo/Loss.lean#L9) · [`RoundTwo.Residual.crossing_class_mem_ker`](../formalization/RoundTwo/Residual.lean#L172) · [`RoundTwo.Residual.crossing_dimension`](../formalization/RoundTwo/Residual.lean#L162)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Equality.Certificate:olean`

## Evaluation and certificates

<a name="paper-proposition-5-1"></a>

### Proposition 5.1 · Image of minimum evaluation

**Collective** · p. 21 · `prop:point-image`

The restricted value image is the scalar field. Evaluation on the entire algebra recovers both coordinates, with rational translation preserving the joint field.

[`RoundFour.polygon_point_bound`](../formalization/Point/Field.lean#L85) · [`RoundFour.value_image`](../formalization/Equality/Algebra.lean#L53) · [`RoundFour.jointField`](../formalization/Point/Field.lean#L15)

[Selected build](reproducibility.md#selected) · `lake build +Point.Maximum:olean`

<a name="paper-proposition-5-2"></a>

### Proposition 5.2 · Equivalent tests for equality

**Full** · p. 22 · `prop:equality-test`

Both equivalences apply to the same multiplication polynomial for every admissible presentation. Length, field structure and generation all matter.

[`RoundFour.polygon_equality`](../formalization/Equality/Main.lean#L23)

[Selected build](reproducibility.md#selected) · `lake build +Equality.Certificate:olean`

<a name="paper-proposition-5-3"></a>

### Proposition 5.3 · Defects in scalar degree

**Collective** · p. 22 · `prop:degree-loss`

Separate the kernel on the value subalgebra from that of the full evaluation. The two dimension identities give the printed decompositions.

[`RoundFour.value_defects`](../formalization/Equality/Loss.lean#L12) · [`RoundFour.value_bounds`](../formalization/Equality/Algebra.lean#L70) · [`RoundFour.polygon_point_bound`](../formalization/Point/Field.lean#L85)

[Selected build](reproducibility.md#selected) · `lake build +Point.Maximum:olean`

**Example 5.4** · p. 23 · `ex:square-length`. The square and the reduced length-four fiber with repeated value −19 are conventional calculations. The formal [quadrilateral witness](../formalization/RoundTwo/Quadrilateral.lean) proves attainment in a different example. It does not certify this collision.

<a name="paper-proposition-5-5"></a>

### Proposition 5.5 · Finite rational certificate

**Partial** · p. 24 · `prop:certificate`

Vanishing, inversion, scalar images, basis images and multiplication data certify the saturated quotient. Lean starts from CData. Effective preprocessing of a raw rational generating set, termination of enumeration and the final effective decision are conventional.

[`RoundFour.certificate_recovery`](../formalization/Equality/Certificate.lean#L138) · [`RoundFour.Certificate`](../formalization/Equality/Certificate.lean#L24) · [`RoundFour.input_presentation`](../formalization/Equality/Presentation.lean#L11) · [`RoundFour.input_basis`](../formalization/Equality/Presentation.lean#L33)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Equality.Certificate:olean`

## Generic incidence

<a name="paper-theorem-6-1"></a>

### Theorem 6.1 · The area generates the generic critical field

**Collective** · p. 25 · `thm:generic-field`

The incidence chart gives the integral generic fiber after localization. Dominance, generic finiteness, separation and the scalar field calculation identify a primitive value on an open set. Attainment at a rational polygon needs the later specialization argument.

[`PolarVolumes.Incidence.incidenceIrreducibility`](../formalization/Results/CoordinateRing.lean#L176) · [`PolarVolumes.Incidence.incidenceDominanceAndDensity`](../formalization/Results/MinimumDensity.lean#L155) · [`PolarVolumes.Incidence.incidenceGenericFiniteness`](../formalization/Results/IncidenceFiber.lean#L66) · [`PolarVolumes.Incidence.genericValueField`](../formalization/Results/GenericValue.lean#L118) · [`PolarVolumes.Incidence.criticalPoints`](../formalization/Results/CoordinateRing.lean#L82) · [`PolarVolumes.Incidence.exists_separated_open`](../formalization/Results/Separation.lean#L326) · [`PolarVolumes.Incidence.specialized_separation`](../formalization/Results/Separation.lean#L343) · [`RoundTwo.Scalar.R7_SCALAR`](../formalization/RoundTwo/Scalar.lean#L9) · [`RoundTwo.Scalar.R7_OPEN`](../formalization/RoundTwo/Scalar.lean#L12)

[Complete build](reproducibility.md#complete) · `lake build`. The thirteen-target selection omits `Results.MinimumDensity`.

<a name="paper-lemma-6-2"></a>

### Lemma 6.2 · Generic boundary conditions

**Full** · p. 25 · `lem:boundary`

The bundled boundary conclusion contains the tests at infinity, singular points and poles. Attribution to the literature is a separate matter.

[`RoundTwo.Boundary.R6a_BOUNDARY`](../formalization/RoundTwo/Boundary.lean#L57)

[Selected build](reproducibility.md#selected) · `lake build +Sharp.Maximum:olean`

<a name="paper-proposition-6-3"></a>

### Proposition 6.3 · Generic valid length

**Collective** · p. 26 · `prop:generic-length`

The total quotient, contribution of the nodes and localized dimension give the count. The alternative logarithmic Chern number calculation by adjunction is conventional and uses the cited external theorem.

[`RoundTwo.Lengths.R6b_LENGTH`](../formalization/RoundTwo/Lengths.lean#L9) · [`RoundTwo.Lengths.R6b_VALID`](../formalization/RoundTwo/Lengths.lean#L12) · [`RoundTwo.Fiber.R6c_REDUCED`](../formalization/RoundTwo/Fiber.lean#L10)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Sharp.Maximum:olean`

## Specialization

<a name="paper-lemma-7-1"></a>

### Lemma 7.1 · Specialization on a progression

**Partial** · p. 30 · `lem:progression`

The indexed primitive polynomial version and the application are formal, using LeanPOLY. The paper gives a broader fraction-field reduction with exclusions and invokes Serre for progression avoidance.

[`Pilot.progression`](../formalization/Pilot/Arithmetic.lean#L69) · [`RoundTwoPlus.primitiveLift`](../formalization/RoundTwoPlus/Primitive.lean#L16) · [`RoundTwoPlus.descent`](../formalization/RoundTwoPlus/Incidence.lean#L12) · [`Sharp.progression`](../formalization/Sharp/Recovery.lean#L33)

[Selected build](reproducibility.md#selected) · `lake build +Sharp.Maximum:olean`

<a name="paper-proposition-7-2"></a>

### Proposition 7.2 · Density and scalar attainment

**Collective** · p. 32 · `prop:density`

Combine density in the chamber with rational realization and scaling to a lattice polygon. The simultaneous point theorem supplies the joint field conclusion.

[`RoundTwoPlus.density`](../formalization/RoundTwoPlus/Targets.lean#L83) · [`RoundTwoPlus.maximum`](../formalization/RoundTwoPlus/Targets.lean#L61) · [`RoundTwoPlus.rationalRealization`](../formalization/RoundTwoPlus/Targets.lean#L10) · [`RoundTwoPlus.latticeScaling`](../formalization/RoundTwoPlus/Targets.lean#L23) · [`RoundFour.point_maximum`](../formalization/Point/Maximum.lean#L46)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Point.Maximum:olean`

## Integral frames

<a name="paper-theorem-8-1"></a>

### Theorem 8.1 · Full degree with a prescribed corner and height

**Collective** · p. 32 · `thm:tall`

Round the real threshold upward to a natural number. Retain the horizontal order from the same chamber witness when identifying the minimizing point. Positive horizontal differences preserve the requested strict bound.

[`Toric.tall_minimizer`](../formalization/Toric/Bend.lean#L80) · [`Toric.tall_chamber`](../formalization/Toric/Bend.lean#L57) · [`Sharp.identify`](../formalization/Sharp/Maximum.lean#L29)

[Selected build](reproducibility.md#selected) · `lake build +Toric.Many:olean`

<a name="paper-lemma-8-2"></a>

### Lemma 8.2 · Bending an integral chain

**Collective** · p. 33 · `lem:bend`

Complete unused frame residues, then project the constructed parameters to the chain. The strict, increasing and height conditions survive. Congruences concern the specified chain edges.

[`Toric.tall_construct`](../formalization/Toric/Bend.lean#L34) · [`Sharp.B1`](../formalization/Sharp/Chain.lean#L56) · [`Sharp.anchored`](../formalization/Sharp/Anchored.lean#L7)

[Complete build](reproducibility.md#complete) · `lake build`. The thirteen-target selection omits `Sharp.Anchored`.

<a name="paper-lemma-8-3"></a>

### Lemma 8.3 · The frame chamber

**Collective** · p. 34 · `lem:frame-chamber`

Read off the ordered chain, positive frame determinant, nonvanishing and transformed fan from the same chamber construction.

[`Toric.tall_chamber`](../formalization/Toric/Bend.lean#L57) · [`Sharp.chamber`](../formalization/Sharp/Chamber.lean#L107) · [`Sharp.C1`](../formalization/Sharp/Covariance.lean#L146)

[Selected build](reproducibility.md#selected) · `lake build +Toric.Many:olean`

<a name="paper-proposition-8-4"></a>

### Proposition 8.4 · Invertible rational substitution

**Full** · p. 35 · `prop:frame`

The substitution equivalence includes both inverse identities after inverting the required denominators.

[`Sharp.frameEquiv`](../formalization/Sharp/Recovery.lean#L22) · [`Sharp.frameInverse`](../formalization/Sharp/Recovery.lean#L19)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Sharp.Maximum:olean`

## Intrinsic geometry

<a name="paper-proposition-9-1"></a>

### Proposition 9.1 · Intrinsic facets and topology

**Partial** · p. 36 · `prop:contact-facets`

The intrinsic cone and strata are formal. The topology theorem gives at most k + 3 facets. The full lattice generation and integral second homology calculation yielding equality use the external topology cited in the paper.

[`Geo.domain`](../formalization/Geo/ForwardDomain.lean#L194) · [`Geo.globalMoment`](../formalization/Geo/Geometry.lean#L21) · [`Geo.cone`](../formalization/Geo/Geometry.lean#L34) · [`Geo.sideModel`](../formalization/Geo/Side.lean#L21) · [`Geo.facets`](../formalization/Geo/Geometry.lean#L46) · [`Geo.strata`](../formalization/Geo/Geometry.lean#L67) · [`Extremal.topology`](../formalization/Extremal/Topology.lean#L23) · [`Geo.Forward.Link`](../formalization/Geo/ForwardLink.lean#L17) · [`Geo.Forward.Eligible`](../formalization/Geo/ForwardEligible.lean#L21)

[Selected build](reproducibility.md#selected) · `lake build +Extremal.Results:olean`

<a name="paper-lemma-9-2"></a>

### Lemma 9.2 · Height and mean identity

**Collective** · p. 37 · `lem:height-mean`

Use constant divergence and the integrated mean relation, with the factor two in the unit-level moment pairing.

[`Extremal.height`](../formalization/Extremal/Trace.lean#L61) · [`Extremal.mean`](../formalization/Extremal/Mean.lean#L27)

[Selected build](reproducibility.md#selected) · `lake build +Extremal.Results:olean`

<a name="paper-lemma-9-3"></a>

### Lemma 9.3 · Radial and angular volume

**Collective** · p. 38 · `lem:cap`

Radial integration and the pushforward supply the angular measure. The cap identity and the balanced condition give the normalized minimum.

[`Extremal.radial`](../formalization/Extremal/Radial.lean#L72) · [`Extremal.pushforward`](../formalization/Extremal/Measure.lean#L70) · [`Extremal.cap_value`](../formalization/Extremal/Polygon.lean#L29) · [`Extremal.minimum`](../formalization/Extremal/Reeb.lean#L24)

[Selected build](reproducibility.md#selected) · `lake build +Extremal.Results:olean`

<a name="paper-proposition-9-4"></a>

### Proposition 9.4 · The polar slice

**Collective** · p. 39 · `prop:toric-polar`

Reconstruct the rational slice and its minimizing point. The general factor 2/(27 ∣det A∣) reduces to 2/27 for a unimodular frame.

[`Extremal.polygon`](../formalization/Extremal/Polygon.lean#L55) · [`Extremal.SliceFrame.cap_formula`](../formalization/Extremal/Polygon.lean#L39) · [`Extremal.SliceFrame.reconstruct`](../formalization/Extremal/Coord.lean#L107) · [`Toric.Competitor.slice`](../formalization/Toric/Reeb.lean#L64) · [`Toric.SliceData`](../formalization/Toric/Reeb.lean#L46)

[Selected build](reproducibility.md#selected) · `lake build +Toric.Reeb:olean`

<a name="paper-proposition-9-5"></a>

### Proposition 9.5 · Realization from diagrams

**Partial** · p. 40 · `prop:toric-realization`

The constructed family has actual metrics, simple connectivity, rational Betti number and measured volume. The printed assertion for every admissible diagram uses external existence and deformation results. Integral topology and the integral first Chern class also use conventional arguments.

[`Fwd.goodFan`](../formalization/Fwd/Cone.lean#L100) · [`Fwd.realize`](../formalization/Fwd/Metric.lean#L26) · [`Fwd.simplyConnected`](../formalization/Fwd/Connectivity.lean#L69) · [`Fwd.betti`](../formalization/Fwd/Betti.lean#L71) · [`Fwd.volume`](../formalization/Fwd/Volume.lean#L19) · [`Fwd.attainment`](../formalization/Fwd/Forward.lean#L27)

[Selected build](reproducibility.md#selected) · `lake build +Extremal.Results:olean`

<a name="paper-lemma-9-6"></a>

### Lemma 9.6 · Rank of the Reeb closure

**Collective** · p. 42 · `lem:reeb-rank`

The [orbit construction](../formalization/Strengthening/RankOrbit.lean) identifies actual flow closures on the free stratum. Use I2_orbit and I2_frame to pass from the given action to the rational span in every height frame. The general rank statement below takes an injective continuous orbit map as input.

[`Strengthening.I2_orbit`](../formalization/Strengthening/Rank.lean#L25) · [`Strengthening.I2_frame`](../formalization/Strengthening/Rank.lean#L34)

[`PolarVolumes.GeneralRank.realized_rank`](../formalization/Results/GeneralRank.lean#L185) · [`Geo.strata`](../formalization/Geo/Geometry.lean#L67)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Strengthening.Rank:olean`

## Examples and characters

<a name="paper-theorem-11-1"></a>

### Theorem 11.1 · Comparisons on fixed manifolds

**Partial** · p. 43 · `thm:comparisons`

Read `Occurs 5 3 11` in order as five vertices, closure rank three and normalized volume degree eleven. Here the second Betti number is two. The link conditions used here include path connectivity. Simple connectivity of these examples requires the lattice and homotopy argument of §9 (Proposition 9.5). The smooth connected-sum identification in §11 uses the cited classification. Additional field comparisons in these examples use the printed arithmetic.

[`PolarVolumes.Plus.rankTwo`](../formalization/Results/PlusCompare.lean#L30) · [`PolarVolumes.Plus.rankThree`](../formalization/Results/PlusCompare.lean#L37) · [`PolarVolumes.Plus.noDegreeLaw`](../formalization/Results/PlusCompare.lean#L56) · [`PolarVolumes.Plus.noVertexLaw`](../formalization/Results/PlusCompare.lean#L64)

[Selected build](reproducibility.md#selected) · `lake build +Applications.Metrics:olean`

<a name="paper-lemma-12-1"></a>

### Lemma 12.1 · Exceptional slopes

**Full** · p. 45 · `lem:slopes`

The bound d − 1 holds for natural slopes and hence for positive integer slopes.

[`Toric.badSlopes`](../formalization/Toric/Slope.lean#L14)

[Selected build](reproducibility.md#selected) · `lake build +Toric.Many:olean`

<a name="paper-corollary-12-2"></a>

### Corollary 12.2 · Shrinking extremal volumes

**Full** · p. 47 · `cor:shrinking`

Expand member and properties in SmallLink. Each record contains the data of a realized Competitor and the set of generating atoms. Lean starts at zero, so the count at index j is j+1. Half-decay, convergence and divergence of the counts are simultaneous.

[`Strengthening.I3_sequence`](../formalization/Strengthening/SmallLink.lean#L104)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Strengthening.SmallLink:olean`

## The determinant cubic

<a name="paper-proposition-13-1"></a>

### Proposition 13.1 · Barycentric parameters

**Collective** · p. 48 · `prop:cubic-cells`

Combine positivity, both moments and the cyclic shift with the two tuple-field identities. The mass is an arbitrary positive real. For the following transport paragraph see also edge_transport, row_transport and affine_fiber in [CellsTransport](../formalization/Strengthening/CellsTransport.lean).

[`Strengthening.II1_formula`](../formalization/Strengthening/Cells.lean#L209) · [`Strengthening.II1_fields`](../formalization/Strengthening/Cells.lean#L261) · [`Strengthening.II1_covariance`](../formalization/Strengthening/CellsCov.lean#L8)

[Selected build](reproducibility.md#selected) · `lake build +Strengthening.CellsTransport:olean`

<a name="paper-theorem-13-2"></a>

### Theorem 13.2 · Fiber and global maxima

**Collective** · p. 49 · `thm:cubic`

The chain expansion and the mass-zero strict inequality give the fiber result. Global optimality includes boundary vanishing. Both global and field results take the polar minimizer and uniqueness as hypotheses. For actual hulls [GlobalPolygon](../formalization/Strengthening/GlobalPolygon.lean) supplies global_polygon and global_admissible via the interior and area dictionaries. The second retains the integral ordering. The normalized maximum generates the scalar field.

[`Strengthening.II2_chain`](../formalization/Strengthening/Cubic.lean#L28) · [`Strengthening.II2_mass`](../formalization/Strengthening/Cubic.lean#L200) · [`Strengthening.II2_fiber`](../formalization/Strengthening/Cubic.lean#L224) · [`Strengthening.II2_global`](../formalization/Strengthening/GlobalBase.lean#L147) · [`Strengthening.II2_fields`](../formalization/Strengthening/Global.lean#L63)

[Selected build](reproducibility.md#selected) · `lake build +Strengthening.GlobalPolygon:olean`

<a name="paper-corollary-13-3"></a>

### Corollary 13.3 · Toric scaling

**Full** · p. 50 · `cor:cubic-scale`

Expand ToricOptimum and ToricScale in the all-frames result. The coordinate cubic has the reciprocal determinant correction. Returning to the original normals cancels it. The two sums are 3 and 2. This statement concerns corresponding frames and realizations. The modulus terminology and its attribution are conventional.

[`Strengthening.II2_toric`](../formalization/Strengthening/Toric.lean#L120)

[Back to the index](#find-a-statement)

[Selected build](reproducibility.md#selected) · `lake build +Strengthening.Toric:olean`

## Appendices

<a name="paper-lemma-a-1"></a>

### Lemma A.1 · Two tests for a power basis

**Conventional** · p. 55 · `lem:two-tests`

The general determinant and modular criterion is proved in the appendix. The arithmetic scripts test specific instances. A finite computation does not supply the general lemma.

<a name="paper-lemma-c-1"></a>

### Lemma C.1 · Data image and alternating kernel

**Collective** · p. 63 · `lem:wach-data`

The image description, kernel equality and pair recurrence yield the rank and parity distinction.

[`Wach.R13_DATA_IMAGE`](../formalization/Wach/R13_DATA_IMAGE.lean#L230) · [`Wach.weight_ker`](../formalization/Wach/R13_DATA_IMAGE.lean#L125) · [`Wach.pair_recur`](../formalization/Wach/R13_DATA_IMAGE.lean#L40)

[Complete build](reproducibility.md#complete) · `lake build`. The thirteen-target selection omits `Wach.R13_DATA_IMAGE`.

<a name="paper-theorem-c-2"></a>

### Theorem C.2 · Quadrilateral likelihood

**Collective** · p. 65 · `thm:wach-likelihood`

The image and tangent test plus simplicity of the scalar roots give the likelihood count. The classification includes parallel cases.

[`Wach.R14_CLASSIFICATION`](../formalization/Wach/R14_CLASSIFICATION.lean#L60) · [`Wach.R14_GENERIC`](../formalization/Wach/R14_GENERIC.lean#L106) · [`Wach.Margins.simple`](../formalization/Wach/Margins.lean#L53) · [`Wach.R14_PARALLEL`](../formalization/Wach/R14_PARALLEL.lean#L13)

[Selected build](reproducibility.md#selected) · `lake build +Wach.R15_COMPARISON:olean`

<a name="paper-theorem-c-3"></a>

### Theorem C.3 · Comparison of exponent families

**Full** · p. 66 · `thm:wach-counts`

The table treats the polar, free and data systems separately on the same polygon. The two parameterized systems have separate open tests. Local lengths are measured at excluded crossings. The last column counts distinct points on the valid open.

[`Wach.R15_COMPARISON`](../formalization/Wach/R15_COMPARISON.lean#L26)

[Selected build](reproducibility.md#selected) · `lake build +Wach.R15_COMPARISON:olean`

<a name="paper-lemma-d-1"></a>

### Lemma D.1 · The negative subspace

**Full** · p. 71 · `lem:chain-index`

Restrict the ambient linear functional in the first conjunct to closed chains. The proof includes the nondeletable quadrilateral.

[`Strengthening.II2_index`](../formalization/Strengthening/Cubic.lean#L107)

[Selected build](reproducibility.md#selected) · `lake build +Strengthening.GlobalPolygon:olean`

<a name="examples"></a>

## Other constructions and consequences

Example 5.4 is a calculation in the paper, outside the 42 classified statements. Its collision of critical values is distinct from the quadrilateral arithmetic checks below.

- **Section 2.** The quadratic, cubic, octic and degree-eleven examples combine polar minima, field and metric proofs. Read the [rank comparison](../formalization/Results/PlusCompare.lean) and [metric extraction](../formalization/Applications/Metrics.lean) together. The latter gives `PolarVolumes.RoundOneClient.quadratic`, `cubic`, `octic` and `degreeEleven`. The [arithmetic program](../manuscript/scripts/verify.py) independently checks the finite data. [Small polygon witnesses](../formalization/Applications/Witnesses.lean) include `ConsumerX.standard`, `ConsumerX.four_vertices` and `ConsumerX.five_vertices`.
- **Sections 4–6.** Start with `RoundTwo.CData` for the algebraic inputs and [the valid localization](../formalization/R4/Valid.lean) for inversion. The [generic incidence model](../formalization/Results/Model.lean) relates optimization to the rational chart. The elementary intersection estimate covers special fibers. The comparison with the cited smoothness and logarithmic counting theorems belongs to the paper.
- **Sections 7–8.** [Progression examples](../formalization/Applications/Progressions.lean) include `Consumer.hexagon`. [The inverse frame](../formalization/Sharp/Recovery.lean) precedes bending and `Sharp.attainment`. The plotted and worked finite inputs are illustrative.
- **Section 10.** For the extremal law, combine [intrinsic reduction](../formalization/Geo/Results.lean), [forward attainment](../formalization/Fwd/Forward.lean) and [the Reeb comparison](../formalization/Toric/Reeb.lean). These supply the unrestricted extrema in C. Add [Rank](../formalization/Strengthening/Rank.lean) for the rank restrictions and the maxima on the full-rank stratum. The basis choice changes coordinates but preserves the embedded field.
- **Section 14.** The mathematical conversion at masses two and three uses Corollary 13.3. The equal-weight illustration is conventional. The physical meanings of the anomaly coefficient and of matched charges require the hypotheses in the text. No operator dictionary follows from indecomposability.
- **Appendices A and B.** [Scalar checks](../manuscript/scripts/verify.py) apply to specified examples. The [certificate structure](../formalization/Equality/Certificate.lean) supplies the basis and multiplication tests for B. See 5.5 for the algorithmic boundary.
- **Appendix C.** [The comparison](../formalization/Wach/R15_COMPARISON.lean) gives generic counts 4, 4 and 2 for the polar, independent and data exponents. [The finite calculations](../manuscript/scripts/verify_c.py) include omitted rulings, the affine projection and local lengths. The literature comparison and its restriction to two preprint versions are conventional. No conclusion about Newton support under all basis changes is asserted.
