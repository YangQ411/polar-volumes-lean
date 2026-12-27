import Results.HolderJet
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace PolarVolumes.Schauder
open Set Filter
open scoped Topology
set_option maxHeartbeats 650000
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} {α M : ℝ}
  {g : E → V} {L : E →L[ℝ] V} {f : V → ℝ}

theorem Jet.affine_derivs (h : Jet U α M f) (ho : IsOpen U) (hg : ∀ x, HasFDerivAt g L x)
    {x : E} (hx : g x ∈ U) :
    DifferentiableAt ℝ (f ∘ g) x ∧ DifferentiableAt ℝ (fderiv ℝ (f ∘ g)) x ∧
    fderiv ℝ (f ∘ g) x = (fderiv ℝ f (g x)).comp L ∧
    ∀ v w, fderiv ℝ (fderiv ℝ (f ∘ g)) x v w = fderiv ℝ (fderiv ℝ f) (g x) (L v) (L w) := by
  let R := (ContinuousLinearMap.compL ℝ E V ℝ).flip L
  have e : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] R ∘ (fderiv ℝ f ∘ g) := by
    filter_upwards [(hg x).continuousAt.eventually (ho.mem_nhds hx)] with y hy
    exact (((h.1 _ hy).1.hasFDerivAt).comp y (hg y)).fderiv
  have q := (R.hasFDerivAt.comp x (((h.1 _ hx).2.1.hasFDerivAt).comp x (hg x))).congr_of_eventuallyEq e
  refine ⟨(h.1 _ hx).1.comp x (hg x).differentiableAt,q.differentiableAt,e.eq_of_nhds,?_⟩
  intro v w
  rw [q.fderiv]
  rfl

lemma affine_op {B : Hess V} {D : Hess E} (L : E →L[ℝ] V)
    (h : ∀ v w, D v w = B (L v) (L w)) : ‖D‖ ≤ ‖B‖ * ‖L‖^2 := by
  apply op_bound (by positivity)
  intro v w
  rw [h]
  calc
    _ ≤ ‖B (L v)‖ * ‖L w‖ := (B (L v)).le_opNorm _
    _ ≤ (‖B‖ * (‖L‖ * ‖v‖)) * (‖L‖ * ‖w‖) :=
      mul_le_mul ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)))
        (L.le_opNorm _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

def affineFactor (α t : ℝ) := 1 + t + t^2 + t^2 * t ^ α

theorem Jet.affine (h : Jet U α M f) (ho : IsOpen U) (hg : ∀ x, HasFDerivAt g L x)
    (ha : 0 < α) (hm : 0 ≤ M) :
    Jet (g ⁻¹' U) α (M * affineFactor α ‖L‖) (f ∘ g) := by
  have hh := fun x (hx : g x ∈ U) => h.affine_derivs ho hg hx
  have hL := norm_nonneg L
  have ht := Real.rpow_nonneg hL α
  constructor
  · intro x hx
    obtain ⟨h₁,h₂,e,d⟩ := hh x hx
    obtain ⟨_,_,h₃,h₄,h₅⟩ := h.1 _ hx
    refine ⟨h₁,h₂,h₃.trans (le_mul_of_one_le_right hm ?_),?_,?_⟩
    · unfold affineFactor; linarith [sq_nonneg ‖L‖,mul_nonneg (sq_nonneg ‖L‖) ht]
    · rw [e]
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      apply mul_le_mul h₄ _ hL hm
      unfold affineFactor; linarith [sq_nonneg ‖L‖,mul_nonneg (sq_nonneg ‖L‖) ht]
    · apply (affine_op L d).trans
      apply mul_le_mul h₅ _ (sq_nonneg _) hm
      unfold affineFactor; linarith [mul_nonneg (sq_nonneg ‖L‖) ht]
  intro x hx y hy
  let B := fderiv ℝ (fderiv ℝ f)
  have hd : dist (g x) (g y) ≤ ‖L‖ * dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hg z).hasFDerivWithinAt) (fun _ _ => le_rfl) (mem_univ y) (mem_univ x)
  refine (affine_op (B:=B (g x) - B (g y)) L (fun v w => ?_)).trans ?_
  · simp only [sub_apply,(hh x hx).2.2.2,(hh y hy).2.2.2,B]
  calc
    _ ≤ (M * (‖L‖ * dist x y)^α) * ‖L‖^2 :=
      mul_le_mul_of_nonneg_right ((h.2 _ hx _ hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hd ha.le) hm)) (sq_nonneg _)
    _ = M * (‖L‖^2 * ‖L‖^α) * dist x y ^ α := by rw [Real.mul_rpow hL dist_nonneg];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by unfold affineFactor; linarith [sq_nonneg ‖L‖]) hm) (by positivity)
#print axioms Jet.affine
end PolarVolumes.Schauder