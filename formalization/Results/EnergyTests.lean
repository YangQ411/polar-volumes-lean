import Results.EnergyGraph
noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse
open scoped Topology ContDiff RealInnerProductSpace

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B]

def tests : Submodule ℝ (Plane → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  zero_mem' := (show ContDiff ℝ ∞ (fun _ : Plane => (0:ℝ)) from contDiff_const)
  smul_mem' c f h := by
    change ContDiff ℝ ∞ f at h
    exact h.const_smul c

lemma tests_smooth (f : tests) : ContDiff ℝ ∞ f.val := f.property

def one : tests := ⟨fun _ => 1,(show ContDiff ℝ ∞ (fun _ : Plane => (1:ℝ)) from contDiff_const)⟩

abbrev L (K : Set Plane) (B : Type) [NormedAddCommGroup B] :=
  Lp B 2 (volume.restrict K)

variable (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W)

def realize (hk : IsCompact K) (F : tests →ₗ[ℝ] Plane → B)
    (hf : ∀ u, Continuous (F u)) : tests →ₗ[ℝ] L K B :=
  let h : ∀ u, MemLp (F u) 2 (volume.restrict K) := fun u =>
    (memLp_two_iff_integrable_sq_norm (hf u).aestronglyMeasurable).mpr
      (((hf u).norm.pow 2).continuousOn.integrableOn_compact hk)
  { toFun := fun u => (h u).toLp (F u)
    map_add' := by
      intro u v
      exact Lp.ext ((h (u+v)).coeFn_toLp.trans (by
        rw [map_add]
        exact ((h u).coeFn_toLp.add (h v).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm))
    map_smul' := by
      intro c u
      exact Lp.ext ((h (c • u)).coeFn_toLp.trans (by
        rw [map_smul]
        filter_upwards [(h u).coeFn_toLp,Lp.coeFn_smul c ((h u).toLp (F u))] with x hx hy
        simp [hy,hx])) }

theorem realize_ae (F : tests →ₗ[ℝ] Plane → B) (hf : ∀ u, Continuous (F u)) (u : tests) :
    ⇑(realize hk F hf u) =ᵐ[volume.restrict K] F u := MemLp.coeFn_toLp
      ((memLp_two_iff_integrable_sq_norm (hf u).aestronglyMeasurable).mpr
      (((hf u).norm.pow 2).continuousOn.integrableOn_compact hk))

theorem realize_norm (F : tests →ₗ[ℝ] Plane → B) (hf : ∀ u, Continuous (F u)) (u : tests) :
    ‖realize hk F hf u‖^2 = ∫ x in K, ‖F u x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realize_ae hk F hf u] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

def differential (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) : tests →ₗ[ℝ] Plane → B where
  toFun u x := W x (fderiv ℝ u.val x)
  map_add' := by
    intro u v
    funext x
    change W x (fderiv ℝ (u.val + v.val) x) = W x _ + W x _
    rw [fderiv_add ((tests_smooth u).differentiable (by simp) x)
      ((tests_smooth v).differentiable (by simp) x),map_add]
  map_smul' := by
    intro c u
    funext x
    change W x (fderiv ℝ (c • u.val) x) = c • W x _
    rw [fderiv_const_smul ((tests_smooth u).differentiable (by simp) x),map_smul]

include hw in
theorem smooth_differential (u : tests) : Continuous (differential W u) :=
  hw.clm_apply ((tests_smooth u).continuous_fderiv (by simp))

def A (hk : IsCompact K) := realize hk tests.subtype (fun u => (tests_smooth u).continuous)

def derivL (hk : IsCompact K) (hw : Continuous W) :=
  realize hk (differential W) (smooth_differential W hw)

theorem deriv_const : derivL W hk hw one = 0 := by
  have h : differential W one = 0 := by
    funext x
    change W x (fderiv ℝ (fun _ : Plane => (1:ℝ)) x) = 0
    simp
  apply Lp.ext
  refine (realize_ae hk (differential W) (smooth_differential W hw) one).trans ?_
  rw [h]
  exact (Lp.coeFn_zero _ _ _).symm

#print axioms deriv_const
end PolarVolumes.Linearization.Model
