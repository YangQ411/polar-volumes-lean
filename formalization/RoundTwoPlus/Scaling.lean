import RoundTwoPlus.Domain
import RoundTwo.Transfer
import Pilot.Cone

/-! Positive dilations of the actual fan and the ordinary polar area. -/
noncomputable section
namespace RoundTwoPlus
open RoundTwo RoundTwo.Gen RoundTwo.Polygon PolarVolumes.Incidence PolarVolumes.Area IntermediateField

/-- Point, domain, minimum and arithmetic correspondence under the same homothety. -/
structure Dilation {k : ℕ} (P Q : Fan (Index k)) (r : ℚ) : Prop where
  points : ∀ i, Q.p i = (r : ℝ) • P.p i
  body : Q.body = (fun z : Plane => (r : ℝ) • z) '' P.body
  inside : interior Q.body = (fun z : Plane => (r : ℝ) • z) '' interior P.body
  interior_iff : ∀ z, (r : ℝ) • z ∈ interior Q.body ↔ z ∈ interior P.body
  area : ∀ z ∈ interior P.body, Q.polarArea ((r : ℝ) • z) = (r : ℝ)⁻¹ ^ 2 * P.polarArea z
  minimum : ∀ z ∈ interior P.body,
    IsMinOn Q.polarArea (interior Q.body) ((r : ℝ) • z) ↔ IsMinOn P.polarArea (interior P.body) z
  fields : ∀ z ∈ interior P.body, ℚ⟮Q.polarArea ((r : ℝ) • z)⟯ = ℚ⟮P.polarArea z⟯
  degree : ∀ z ∈ interior P.body,
    Module.finrank ℚ ℚ⟮Q.polarArea ((r : ℝ) • z)⟯ = Module.finrank ℚ ℚ⟮P.polarArea z⟯

namespace Scaling
variable {k : ℕ} (P : Fan (Index k)) {t : ℝ} (ht : 0 < t)

private lemma detScale (a : ℝ) (v w : Plane) :
    wedge (a • v) (a • w) = a^2 * wedge v w := by
  simp [wedge]
  ring

private lemma dotScale (a : ℝ) (v w : Plane) :
    dot (a • v) (a • w) = a^2 * dot v w := by
  simp [dot]
  ring

/-- Scale both the vertices and the unnormalized edge normals. -/
def dilated (ht : 0 < t) : Fan (Index k) where
  p i := t • P.p i
  u i := t • P.u i
  prev := P.prev
  next := P.next
  inj := by
    intro i j e
    apply P.inj
    simpa only [inv_smul_smul₀ ht.ne'] using congrArg (fun v : Plane => t⁻¹ • v) e
  rot := by
    intro i y
    have e := P.rot i y
    simp only [wedge, dot, Pi.smul_apply, smul_eq_mul] at e ⊢
    linear_combination t * e
  ends := P.ends
  face := by
    intro i
    rw [dotScale, dotScale, P.face]
  support := by
    intro i j
    rw [dotScale, dotScale]
    exact mul_le_mul_of_nonneg_left (P.support i j) (sq_nonneg t)
  pos := by
    intro i
    rw [detScale]
    exact mul_pos (sq_pos_of_pos ht) (P.pos i)

theorem slack (ht : 0 < t) (i : Index k) (z : Plane) :
    (dilated P ht).slack i (t • z) = t^2 * P.slack i z := by
  simp only [Fan.slack, dilated, dotScale, mul_sub]

theorem normal (ht : 0 < t) (i : Index k) (z : Plane) :
    (dilated P ht).normal i (t • z) = t⁻¹ • P.normal i z := by
  rw [Fan.normal, slack, Fan.normal]
  change (t^2 * P.slack i z)⁻¹ • (t • P.u i) = _
  rw [smul_smul, smul_smul, mul_inv_rev, mul_assoc]
  rw [show (t ^ 2)⁻¹ * t = t⁻¹ by field_simp, mul_comm]

theorem mem (ht : 0 < t) (z : Plane) :
    t • z ∈ (dilated P ht).body ↔ z ∈ P.body := by
  rw [Fan.mem_body_iff, Fan.mem_body_iff]
  apply forall_congr'
  intro i
  rw [slack, mul_nonneg_iff_of_pos_left (sq_pos_of_pos ht)]

theorem interior_mem (ht : 0 < t) (z : Plane) :
    t • z ∈ interior (dilated P ht).body ↔ z ∈ interior P.body := by
  rw [Fan.interior_iff, Fan.interior_iff]
  apply forall_congr'
  intro i
  rw [slack, mul_pos_iff_of_pos_left (sq_pos_of_pos ht)]

private lemma image (ht : 0 < t) {U V : Set Plane} (hyp : ∀ z, t • z ∈ V ↔ z ∈ U) :
    V = (fun z : Plane => t • z) '' U := by
  ext y
  constructor
  · intro hy
    refine ⟨t⁻¹ • y, (hyp _).mp ?_, smul_inv_smul₀ ht.ne' y⟩
    rwa [smul_inv_smul₀ ht.ne']
  · rintro ⟨z,hz,rfl⟩
    exact (hyp z).mpr hz

theorem area (ht : 0 < t) (z : Plane) (hz : z ∈ interior P.body) :
    (dilated P ht).polarArea (t • z) = t⁻¹ ^ 2 * P.polarArea z := by
  rw [Fan.area_formula _ _ ((interior_mem P ht z).mpr hz), P.area_formula _ hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fan.normal_det, ← P.normal_det, normal, normal, detScale]
  exact mul_div_assoc _ _ _


theorem minimum (ht : 0 < t) (z : Plane) (hz : z ∈ interior P.body) :
    IsMinOn (dilated P ht).polarArea (interior (dilated P ht).body) (t • z) ↔
    IsMinOn P.polarArea (interior P.body) z := by
  have hpos : 0 < t⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr ht)
  constructor
  · intro hm y hy
    have e : (dilated P ht).polarArea (t • z) ≤ (dilated P ht).polarArea (t • y) :=
      hm ((interior_mem P ht y).mpr hy)
    rwa [area P ht z hz, area P ht y hy, mul_le_mul_iff_right₀ hpos] at e
  · rw [image ht (interior_mem P ht)]
    rintro hm _ ⟨y, hy, rfl⟩
    change (dilated P ht).polarArea (t • z) ≤ (dilated P ht).polarArea (t • y)
    rw [area P ht z hz, area P ht y hy]
    exact mul_le_mul_of_nonneg_left (hm hy) hpos.le

theorem division (k : ℕ) (q : Index k → ℚ × ℚ) (r : ℚ) :
    rowCast k (divideRows k q r) = (r : ℝ)⁻¹ • rowCast k q := by
  ext i <;> simp [rowCast, divideRows, div_eq_mul_inv, mul_comm]

theorem realization (q : Index k → ℚ × ℚ) (h : Realizes k q P) (r : ℚ) (hr : 0 < (r : ℝ)) :
    Realizes k (divideRows k q r) (dilated P hr) := by
  constructor
  · change rowCast k (divideRows k q r) ∈ strictRows (σ k)
    rw [division]
    exact Pilot.strict_smul h.strict (inv_pos.mpr hr)
  · exact h.next
  · simpa using (interior_mem P hr 0).mpr h.zero
  · rw [division, ← h.rows]
    funext i
    have e := normal P hr i 0
    rw [smul_zero] at e
    simp [facets, xy, e]
  · exact (Fan.extreme _).symm
  · intro i
    refine ⟨(h.edge i).1, ?_⟩
    intro j hji hjn
    change 0 < wedge ((r : ℝ) • P.p (σ k i) - (r : ℝ) • P.p i)
      ((r : ℝ) • P.p j - (r : ℝ) • P.p i)
    rw [← smul_sub, ← smul_sub, detScale]
    exact mul_pos (sq_pos_of_pos hr) ((h.edge i).2 j hji hjn)
  · intro i j
    change (dilated P hr).slack j ((r : ℝ) • P.p i) = 0 ↔ _
    rw [slack, mul_eq_zero, or_iff_right (sq_pos_of_pos hr).ne', h.tight]
  · intro i j
    obtain ⟨x,hx⟩ := h.rational i j
    refine ⟨r*x, ?_⟩
    change ((r*x : ℚ) : ℝ) = (r : ℝ) * P.p i j
    rw [Rat.cast_mul,hx]

theorem arithmetic (r : ℚ) (hr : 0 < r) (ht : 0 < (r : ℝ)) (z : Plane)
    (hz : z ∈ interior P.body) :
    ℚ⟮(dilated P ht).polarArea ((r : ℝ) • z)⟯ = ℚ⟮P.polarArea z⟯ ∧
    Module.finrank ℚ ℚ⟮(dilated P ht).polarArea ((r : ℝ) • z)⟯ =
      Module.finrank ℚ ℚ⟮P.polarArea z⟯ := by
  have e := Transfer.rescale (P.polarArea z) (r⁻¹ ^ 2) (by positivity)
  rw [area P ht z hz]
  have hc : algebraMap ℚ ℝ (r⁻¹ ^ 2) = (r : ℝ)⁻¹ ^ 2 := by simp
  rw [hc] at e
  exact ⟨e.1.symm, e.2.1.symm⟩

end Scaling

/-- Positive rational homotheties preserve scalar degree on the whole interior. -/
theorem scale (k : ℕ) (q : Index k → ℚ × ℚ) (P : Fan (Index k)) (h : Realizes k q P)
    (r : ℚ) (hr : 0 < r) :
    ∃ Q : Fan (Index k), Realizes k (divideRows k q r) Q ∧ Dilation P Q r := by
  have ht : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨Scaling.dilated P ht, Scaling.realization P q h r ht, fun _ => rfl,
    Scaling.image ht (Scaling.mem P ht), Scaling.image ht (Scaling.interior_mem P ht),
    Scaling.interior_mem P ht, Scaling.area P ht, Scaling.minimum P ht,
    fun z hz => (Scaling.arithmetic P r hr ht z hz).1,
    fun z hz => (Scaling.arithmetic P r hr ht z hz).2⟩

end RoundTwoPlus
