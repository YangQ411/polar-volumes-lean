import Strengthening.Line
import Strengthening.RankTheory
import Strengthening.RankWeights

/-! Intrinsic Reeb orbit dimension, rational-height transfer and the extremal strata. -/
noncomputable section
namespace Strengthening
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set Geo.Forward P2B P3A Extremal RoundFour
open _root_.Toric
open PolarVolumes.GeneralRank PolarVolumes.Area
open PolarVolumes.Reduction.Patch (Coord)
open PolarVolumes.PentagonToric (Vec)
open UnitAddTorus
open scoped IntermediateField Real Matrix
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k : ℕ} {b : E 3} {v : ℝ} {C : Set P6.Dual}

/-- The given link action realizes the Reeb flow, in radians, with generic
orbit closures modeled on a torus of real dimension rankQ b. -/
theorem I2_orbit {M J : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace Coord M] {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
    {ν : Measure M} {a : C(Reduction.T,C(M,M))}
    {ξ : J → Domain → Domain} {η : J → P2Q.Form} (he : Eligible k D g ξ η a b ν) :
    GenericRank D ξ a b (rankQ b) :=
  generic_rank he

/-- The same facets and height work for every rational height frame.
The formula applies also to any supplied minimizing slice. -/
theorem I2_frame (hc : Competitor k b v C) :
    (∃ (W : Finset (Z 3)) (L : P6.Dual), Nonempty (SliceFrame L) ∧
      ∀ a : SliceFrame L, SliceData k b v C W L a ∧ FrameIdentity b v W a) ∧
    ∀ (W : Finset (Z 3)) (L : P6.Dual) (a : SliceFrame L),
      SliceData k b v C W L a → FrameIdentity b v W a := by
  obtain ⟨W,L,ne,all⟩ := every_slice hc
  exact ⟨⟨W,L,ne,fun a => ⟨all a,frame_identity (all a)⟩⟩,fun _ _ _ => frame_identity⟩

/-- Weight separation concerns the full effective lattice, then the closed
semigroup and its atoms. The Fourier and fan formulas use those same exponents. -/
theorem I2_weights (hc : Competitor k b v C) (hr : rankQ b = 3) :
    Function.Injective (weight b) ∧
    (∀ m n, weight b m = weight b n ↔ m = n) ∧
    InjOn (weight b) {m | regular C m} ∧ InjOn (weight b) {m | latticeAtom C m} ∧
    (∀ m, regular C m → m ≠ 0 → 0 < weight b m) ∧
    (∀ (m : Z 3) (t : ℝ), mFourier m (radians (t • b)) =
      Complex.exp (Complex.I * t * (weight b m : ℂ))) ∧
    (∀ (m : Z 3) (U V : Mat ℤ), U*V = 1 →
      weight (Matrix.vecMul b ((Int.castRingHom ℝ).mapMatrix U)) (V.mulVec m) = weight b m) ∧
    (∀ z : Plane, b = Comparison.direction z →
      (∀ m, weight b (toLattice m) = delta z m) ∧ Function.Injective (delta z) ∧
      ∀ (j : ℕ) (s : Sharp.Param j ℤ), InjOn (delta z) {m | atom s m}) ∧
    (∀ (j : ℕ) (s : Sharp.Param j ℤ) (m : Vec),
      latticeAtom (characterCone (Fwd.ray s)) (toLattice m) ↔ atom s m) := by
  have h := weight_injective hr
  refine ⟨h,fun _ _ => h.eq_iff,h.injOn,h.injOn,regular_pos hc,fourier_reeb b,
    weight_transport b,?_,fun _ => atom_iff_lattice⟩
  intro z he
  exact ⟨by rw [he]; exact weight_delta z,(rank_three_weights hr).2.2 z he⟩


private theorem line_bound : LineBound := by
  intro s n hs hq hd hn count z hz hm hdep
  exact (I1 hs hq hd hn count z hz hm hdep).2.2.2.1

/-- Rank one and triangular slices are rational. All ranks at most two obey
the linear degree bound, here also at k = 0. -/
theorem I2_low (hc : Competitor k b v C) :
    (1:ℝ) ∈ spanQ b ∧ rankQ b ≤ 3 ∧
    (rankQ b = 1 → RationalDegrees b v) ∧ (k = 0 → RationalDegrees b v) ∧
    (∀ (W : Finset (Z 3)) (L : P6.Dual) (a : SliceFrame L),
      SliceData k b v C W L a → W.card = 3 → RationalDegrees b v) ∧
    (rankQ b ≤ 2 → ℚ⟮v⟯ ≤ reebField b ∧
      Module.finrank ℚ ℚ⟮v⟯ ≤ Module.finrank ℚ (reebField b) ∧
      Module.finrank ℚ (reebField b) ≤ 2*k+1) := by
  refine ⟨contains_one hc,rank_upper b,rational_degrees hc,?_,
    fun _ _ _ d => triangle_degrees hc d,fun hr =>
      ⟨hc.bound.2.2.1,hc.bound.2.2.2.1,low_of_line line_bound hc hr⟩⟩
  intro hk
  obtain ⟨_,_,_,d⟩ := hc.slice
  have := d.lower
  have := d.upper
  exact triangle_degrees hc d (by omega)

theorem maximal_rank (hk : 1 ≤ k) (hc : Competitor k b v C)
    (hv : Module.finrank ℚ ℚ⟮v⟯ = 2*k^2+k+1) : rankQ b = 3 := by
  have h := hc.bound.2.2.2.2.2 hv
  apply max_of_line line_bound hk hc
  rw [← h,hv]

def rankThreeDegrees (k : ℕ) (f : E 3 → ℝ → ℕ) : Set ℕ :=
  {r | ∃ b v C, Competitor k b v C ∧ rankQ b = 3 ∧ f b v = r}

/-- Both restricted extrema are realized together. On the unrestricted
domain each kind of maximal degree forces rank three, and a volume-degree
maximum identifies the two embedded fields. -/
theorem I2_max (hk : 1 ≤ k) :
    let d := 2*k^2+k+1
    d = 2*k+1 + k*(2*k-1) ∧ 0 < k*(2*k-1) ∧
    (∀ b v C, Competitor k b v C →
      Module.finrank ℚ ℚ⟮v⟯ ≤ d ∧ Module.finrank ℚ (reebField b) ≤ d ∧
      (Module.finrank ℚ (reebField b) = d → rankQ b = 3) ∧
      (Module.finrank ℚ ℚ⟮v⟯ = d → rankQ b = 3 ∧ ℚ⟮v⟯ = reebField b)) ∧
    IsGreatest (rankThreeDegrees k (fun b _ => Module.finrank ℚ (reebField b))) d ∧
    IsGreatest (rankThreeDegrees k (fun _ v => Module.finrank ℚ ℚ⟮v⟯)) d ∧
    ∃ b v C, Competitor k b v C ∧ rankQ b = 3 ∧
      Module.finrank ℚ ℚ⟮v⟯ = d ∧ Module.finrank ℚ (reebField b) = d ∧
      ℚ⟮v⟯ = reebField b := by
  obtain ⟨b,v,C,hc,hv,hb,he⟩ := (reeb_maximum k).2.2.2.2
  have hr := maximal_rank hk hc hv
  refine ⟨(strict_gap hk).1,(strict_gap hk).2,?_,
    ⟨⟨b,v,C,hc,hr,hb⟩,?_⟩,⟨⟨b,v,C,hc,hr,hv⟩,?_⟩,b,v,C,hc,hr,hv,hb,he⟩
  · intro x w S h
    obtain ⟨_,_,_,lo,up,eq⟩ := h.bound
    exact ⟨lo.trans up,up,max_of_line line_bound hk h,fun hw => ⟨maximal_rank hk h hw,eq hw⟩⟩
  · rintro r ⟨_,_,_,h,_,rfl⟩
    exact h.bound.2.2.2.2.1
  · rintro r ⟨_,_,_,h,_,rfl⟩
    exact h.bound.2.2.2.1.trans h.bound.2.2.2.2.1

end Strengthening
