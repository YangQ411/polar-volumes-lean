import Strengthening.RankBase
import Toric.Reeb

/-! Universal rational frames, rational rank one, triangular slices and the strict gap. -/
noncomputable section
namespace Strengthening
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set Geo Geo.Forward Geo.Transport P2B P3A Extremal RoundFour
open _root_.Toric
open PolarVolumes.GeneralRank PolarVolumes.Area
open scoped IntermediateField Real Matrix
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k : ℕ} {b : E 3} {v : ℝ} {C : Set P6.Dual}
  {W : Finset (Z 3)} {L : P6.Dual} {a : SliceFrame L}

/-- Keep the intrinsic height and labels fixed, varying the height frame.
This is the cap computation in Toric.Competitor.slice before choosing a frame. -/
theorem every_slice (hc : Competitor k b v C) :
    ∃ (W : Finset (Z 3)) (L : P6.Dual), Nonempty (SliceFrame L) ∧
      ∀ a : SliceFrame L, SliceData k b v C W L a := by
  obtain ⟨M,tm,mm,cm,J,D,g,ξ,η,t,ν,h,d,hf,rfl,rfl⟩ := hc
  let _ := h.action
  let _ := h.coneAction
  let _ := h.count
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  obtain ⟨W,H⟩ := (linkReduction h d).1
  obtain ⟨L,hb,hl,hd⟩ := Extremal.height h d hf H
  have hm : Measurable (coords ∘ h.μ d) := (coordinates_cont.comp H.cont).measurable
  have hp : Pushed (Mass.cm ν) (h.μ d) W := pushforward h d W H
  have hr := Extremal.minimum h d H hd
  have G := H.out.link.toPolyhedral
  refine ⟨W,L,make_frame G hl,fun a => ?_⟩
  let z := (3:ℝ)⁻¹ • a.pt b
  have hz := a.reeb_interior G hl hb
  have hD : a.Q.det ≠ 0 := by
    intro he
    apply a.reg
    change a.A.det = 0
    rw [a.rationalDet,he]
    norm_num
  have hq : 0 < (2 / (27 * |a.Q.det|) : ℚ) := by positivity
  have ez := a.cap_formula G hl hm hp z hz
  rw [show a.dir z = b from a.reconstruct hb] at ez
  refine ⟨H.out.image,?_,G.nonempty,hb,hl,(three G).1,Extremal.topology h d H,
    a.vertices G hl,a.count G hl,hz,?_,hq,by rw [← hr.1]; exact ez,slice_field a b hb⟩
  · rw [H.out.image, ← G.cone]
    exact G.reeb
  · intro x hx
    have le := hr.2 (a.dir x) (a.inside hx hl) (a.charge_dir x)
    have lt : 0 < ((2 / (27 * |a.Q.det|) : ℚ) : ℝ) := by exact_mod_cast hq
    apply le_of_mul_le_mul_left _ lt
    change _ * RoundTwo.Minimum.area (a.body W) z ≤ _ * RoundTwo.Minimum.area (a.body W) x
    rw [← ez,← a.cap_formula G hl hm hp x hx]
    gcongr

def FrameIdentity (b : E 3) (v : ℝ) (W : Finset (Z 3)) {L : P6.Dual} (a : SliceFrame L) : Prop :=
  let z := (3:ℝ)⁻¹ • a.pt b
  let V := RoundTwo.Minimum.area (a.body W) z
  a.dir z = b ∧ a.comp b = ![3*z 0,3*z 1,3] ∧
  v = 2*V / (27 * |a.A.det|) ∧
  spanQ b = spanQ ![1,z 0,z 1] ∧ rankQ b = rankQ ![1,z 0,z 1] ∧
  reebField b = jointField z ∧ ℚ⟮v⟯ = ℚ⟮V⟯ ∧
  (∀ m : Z 3, weight b m = ![3*z 0,3*z 1,(3:ℝ)] ⬝ᵥ a.A.mulVec (ivec m))

theorem frame_identity (d : SliceData k b v C W L a) : FrameIdentity b v W a := by
  let z := (3:ℝ)⁻¹ • a.pt b
  have eq : a.comp b = ![3*z 0,3*z 1,3] := by
    funext i
    fin_cases i <;> simp [z,SliceFrame.pt,a.charge,d.height]
  have hs := slice_span a b d.height
  refine ⟨a.reconstruct d.height,eq,?_,hs.1,hs.2,d.field,?_,?_⟩
  · rw [d.volume,a.rationalDet]
    push_cast
    ring
  · rw [d.volume]
    exact (RoundTwo.Transfer.rescale _ _ d.positive.ne').1.symm
  · intro m
    have e := a.pairing b (dual (ivec m))
    rw [coords_dual,eq] at e
    exact e.symm

theorem contains_one (hc : Competitor k b v C) : (1:ℝ) ∈ spanQ b := by
  obtain ⟨_,_,a,d⟩ := hc.slice
  rw [(slice_span a b d.height).1]
  exact entry_mem _ 0

theorem rank_upper (b : E 3) : rankQ b ≤ 3 := by
  simpa only [Fintype.card_fin,Set.finrank,rankQ] using (finrank_range_le_card (R := ℚ) b)

theorem rank_one_iff (hc : Competitor k b v C) :
    rankQ b = 1 ↔ reebField b = ⊥ := by
  have ho := contains_one hc
  constructor
  · intro h
    have he : spanQ b = Submodule.span ℚ {(1:ℝ)} :=
      eq_span_singleton_of_mem_of_finrank_eq_one h ho one_ne_zero
    apply eq_bot_iff.mpr
    apply reebField_le.mpr
    intro i
    have hi := entry_mem b i
    rw [he,Submodule.mem_span_singleton] at hi
    obtain ⟨q,hq⟩ := hi
    apply IntermediateField.mem_bot.mpr
    exact ⟨q,by simpa only [Algebra.smul_def,mul_one] using hq⟩
  · intro h
    have he : spanQ b = Submodule.span ℚ {(1:ℝ)} := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ho))
      rintro _ ⟨i,rfl⟩
      have hi := coord_mem b i
      rw [h,IntermediateField.mem_bot] at hi
      obtain ⟨q,hq⟩ := hi
      exact Submodule.mem_span_singleton.mpr ⟨q,by rw [Algebra.smul_def,mul_one,hq]⟩
    change Module.finrank ℚ (spanQ b) = 1
    rw [he,finrank_span_singleton one_ne_zero]

def RationalDegrees (b : E 3) (v : ℝ) : Prop :=
  rankQ b = 1 ∧ reebField b = ⊥ ∧ ℚ⟮v⟯ = ⊥ ∧
  Module.finrank ℚ (reebField b) = 1 ∧ Module.finrank ℚ ℚ⟮v⟯ = 1

theorem rational_degrees (hc : Competitor k b v C) (hr : rankQ b = 1) :
    RationalDegrees b v := by
  have hb := (rank_one_iff hc).mp hr
  have hv : ℚ⟮v⟯ = ⊥ := eq_bot_iff.mpr (hc.bound.2.2.1.trans hb.le)
  exact ⟨hr,hb,hv,IntermediateField.finrank_eq_one_iff.mpr hb,
    IntermediateField.finrank_eq_one_iff.mpr hv⟩

theorem triangle_degrees (hc : Competitor k b v C) (d : SliceData k b v C W L a)
    (ht : W.card = 3) : RationalDegrees b v := by
  let z := (3:ℝ)⁻¹ • a.pt b
  obtain ⟨hf,_,_,hu,_⟩ := point_degree a.sites_finite a.sites_rat
    ⟨z,d.interior_pt⟩ d.lower d.count z d.interior_pt d.minimum
  rw [ht] at hu
  have h1 : Module.finrank ℚ (jointField z) = 1 :=
    le_antisymm hu (Module.finrank_pos (R := ℚ) (M := jointField z))
  apply rational_degrees hc
  rw [rank_one_iff hc,d.field]
  exact IntermediateField.finrank_eq_one_iff.mp h1

/-- The sole line estimate used in the rank argument. -/
def LineBound : Prop :=
  ∀ {s : Set Plane} {n : ℕ}, s.Finite → (∀ x ∈ s, RoundTwo.Polygon.RationalPoint x) →
    (interior (convexHull ℝ s)).Nonempty → 4 ≤ n →
    Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ) →
    ∀ z ∈ interior (convexHull ℝ s),
      IsMinOn (RoundTwo.Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z →
      ¬ LinearIndependent ℚ ![1,z 0,z 1] → jointDegree z ≤ 2*n-5

theorem low_of_line (line : LineBound) (hc : Competitor k b v C)
    (hr : rankQ b ≤ 2) : Module.finrank ℚ (reebField b) ≤ 2*k+1 := by
  obtain ⟨W,L,a,d⟩ := hc.slice
  have hn := d.lower
  by_cases ht : W.card = 3
  · rw [(triangle_degrees hc d ht).2.2.2.1]
    omega
  let z := (3:ℝ)⁻¹ • a.pt b
  have hd : ¬ LinearIndependent ℚ ![1,z 0,z 1] := by
    intro hl
    have eq : rankQ ![1,z 0,z 1] = 3 := by simpa [rankQ] using finrank_span_eq_card hl
    have he := (slice_span a b d.height).2
    change rankQ b = rankQ ![1,z 0,z 1] at he
    omega
  have h := line a.sites_finite a.sites_rat ⟨z,d.interior_pt⟩
    (show 4 ≤ W.card by omega) d.count z d.interior_pt d.minimum hd
  rw [d.field]
  exact h.trans (by have := d.upper; omega)

theorem strict_gap (hk : 1 ≤ k) :
    2*k^2+k+1 = 2*k+1 + k*(2*k-1) ∧ 0 < k*(2*k-1) := by
  have ht : 1 ≤ 2*k := by omega
  refine ⟨?_,Nat.mul_pos hk (by omega)⟩
  rw [Nat.mul_sub, mul_one]
  have := Nat.sub_add_cancel (show k ≤ k*(2*k) from Nat.le_mul_of_pos_right _ ht)
  nlinarith

theorem max_of_line (line : LineBound) (hk : 1 ≤ k) (hc : Competitor k b v C)
    (hb : Module.finrank ℚ (reebField b) = 2*k^2+k+1) : rankQ b = 3 := by
  have gap := strict_gap hk
  have up := rank_upper b
  by_contra he
  have h := low_of_line line hc (by omega)
  omega

end Strengthening
