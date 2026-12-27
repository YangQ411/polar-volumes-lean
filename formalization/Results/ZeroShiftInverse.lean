import Results.ZeroShiftGraph
noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse Input Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

set_option maxHeartbeats 1800000 in
theorem labelled_poincare (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (hk : IsCompact (body v z))
    (S : Plane → Label.End2)
    (hc : ∀ y ∈ body v z, ContinuousAt S y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z S y)
    (he : ∀ y ∈ interior (body v z), let G := Weight.M v F z S y
      G e₀ 1 = G e₁ 0 ∧ 0 < G e₀ 0 ∧ 0 < G e₁ 1)
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ α,
      ‖W y α‖^2 = cotNorm (Weight.M v F z S y) α)
    (m : space hk W hw →L[ℝ] ℝ) (me : m (unitTest hk W hw) ≠ 0) :
    ∃ C : ℝ, ∀ x : space hk W hw,
      ‖x - (m x / m (unitTest hk W hw)) • unitTest hk W hw‖^2 ≤ C * energy (J hk W hw) x x := by
  obtain ⟨L,hL,hbnd⟩ := Weight.J_bound v z S hk hc
  obtain ⟨ρ,C,hr,hs,hC,hb⟩ := Compactness.control_long height hv hL z
  obtain ⟨D,_,ha⟩ := Compactness.anchored (Transverse.convex F v hv z) hk hr hs hC
  refine graph_poincare hk W hw (D:=D) ?_ m me
  intro u
  refine ha u.val (fun y => ‖W y (fderiv ℝ u.val y)‖^2) ((tests_smooth u).of_le (by simp))
    ((smooth_differential W hw u).norm.pow 2) (fun _ => sq_nonneg _)
    (hb u.val (fun y => ‖W y (fderiv ℝ u.val y)‖^2) (fun _ => sq_nonneg _) ?_)
  intro y hy d
  have g := dual_cauchy _ (Weight.det_pos v F z S hv hd y hy) (he y hy).1
    (fderiv ℝ u.val y) d
  rw [← hf y hy] at g
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e : dot (Weight.M v F z S y d) d =
      dot (fderiv ℝ (Input.Reference.g v F z) y d) d + dot (S y d) d := by
    simp [Weight.M,dot]
    ring
  rw [e]
  exact add_le_add le_rfl (hbnd y (interior_subset hy) d)


set_option maxHeartbeats 1800000 in
theorem zero_inverse (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (hk : IsCompact (body v z))
    (S : Plane → Label.End2)
    (hc : ∀ y ∈ body v z, ContinuousAt S y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z S y)
    (he : ∀ y ∈ interior (body v z), let G := Weight.M v F z S y
      G e₀ 1 = G e₁ 0 ∧ 0 < G e₀ 0 ∧ 0 < G e₁ 1)
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ α,
      ‖W y α‖^2 = cotNorm (Weight.M v F z S y) α)
    (m : space hk W hw →L[ℝ] ℝ) (me : m (unitTest hk W hw) ≠ 0) :
    let j := J hk W hw
    let e := unitTest hk W hw
    ∃ (R : L (body v z) ℝ × ℝ →L[ℝ] space hk W hw × ℝ) (M : ℝ), 0 < M ∧
      ∀ g b, ‖R (g,b)‖ ≤ M * max ‖g‖ ‖b‖ ∧
        (R (g,b)).2 = -⟪g,j e⟫ / ‖j e‖^2 ∧
        ∀ x, x = R (g,b) ↔ m x.1 = b ∧
          ∀ y, -energy j x.1 y - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫ := by
  have : CompleteSpace (space hk W hw) :=
    Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  let j := J hk W hw
  let e := unitTest hk W hw
  have hJ := labelled_compact height hv hz hk S hc hd he W hw hf
  obtain ⟨C,hb⟩ := labelled_poincare height hv hz hk S hc hd he W hw hf m me
  have ker : ∀ x, (∀ y, energy j x y = (0:ℝ) * ⟪j x,j y⟫) → ∃ a : ℝ, x = a • e := by
    intro x hx
    refine ⟨m x / m e,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    have hp := hb x
    rw [hx x,zero_mul,mul_zero] at hp
    exact le_antisymm (le_of_sq_le_sq (by simpa using hp) le_rfl) (norm_nonneg _)
  obtain ⟨R,M,hM,hr⟩ := weak_inverse j e m 0 (constant_energy hk W hw) me ker hJ
  refine ⟨R,M,hM,?_⟩
  intro g b
  obtain ⟨hn,hs⟩ := hr g b
  simp only [zero_mul,add_zero] at hs
  refine ⟨hn,?_,hs⟩
  have h := (((hs _).mp rfl).2 e)
  have ec (x) : energy j x e = 0 := by
    rw [energy,real_inner_comm e x,real_inner_comm (j e) (j x)]
    exact constant_energy hk W hw x
  have hu : ‖j e‖^2 = ‖e‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    exact (sub_eq_zero.mp (ec e)).symm
  have he' : e ≠ 0 := fun hh => me (by change m e = 0;rw [hh,map_zero])
  rw [ec,real_inner_self_eq_norm_sq] at h
  have hh : ‖j e‖^2 ≠ 0 := by rw [hu];exact pow_ne_zero _ (norm_ne_zero_iff.mpr he')
  rw [eq_div_iff hh]
  linarith only [h]

#print axioms labelled_poincare
#print axioms zero_inverse
end PolarVolumes.Linearization.Model