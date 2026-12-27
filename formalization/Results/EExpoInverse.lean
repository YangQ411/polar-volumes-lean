import Results.EExpoDerivative
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet


def J (f : Z → Z) (x : Z) := (fderiv ℝ f x).inverse

def K (f : Z → Z) (u v : Z) (x : Z) := fderiv ℝ (J f) x (J f x u) v

def Regular (f : Z → Z) (x : Z) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ (fderiv ℝ f x).IsInvertible

structure InverseJet (f : Z → Z) (x : Z) (g : Z → Z) : Prop where
  smooth : ContDiffAt ℝ ∞ g (f x)
  left : ∀ᶠ y in 𝓝 x, g (f y) = y
  right : ∀ᶠ z in 𝓝 (f x), f (g z) = z
  first : fderiv ℝ g (f x) = J f x
  second : ∀ u v, fderiv ℝ (fderiv ℝ g) (f x) u v = K f u v x

theorem J_smooth {f : Z → Z} {x : Z} (h : Regular f x) :
    ContDiffAt ℝ ∞ (J f) x :=
  h.2.contDiffAt_map_inverse.comp x (h.1.fderiv_right (by simp))

theorem K_smooth {f : Z → Z} {x : Z} (h : Regular f x) (u v : Z) :
    ContDiffAt ℝ ∞ (K f u v) x := by
  have a := J_smooth h
  exact (((a.fderiv_right (m:=∞) (by simp)).clm_apply
    (a.clm_apply (contDiffAt_const (c:=u)))).clm_apply (contDiffAt_const (c:=v)))

theorem inverse_exists {f : Z → Z} {x : Z} (h : Regular f x) :
    ∃ g, InverseJet f x g := by
  obtain ⟨e,he⟩ := h.2
  have hd : HasFDerivAt f (e : Z →L[ℝ] Z) x := by
    rw [he]; exact (h.1.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let g := h.1.localInverse hd hn
  have hg : ContDiffAt ℝ ∞ g (f x) := h.1.to_localInverse hd hn
  have hl : ∀ᶠ y in 𝓝 x, g (f y) = y := (h.1.hasStrictFDerivAt hd hn).eventually_left_inverse
  have hr : ∀ᶠ z in 𝓝 (f x), f (g z) = z := (h.1.hasStrictFDerivAt hd hn).eventually_right_inverse
  have hJ : (fderiv ℝ g ∘ f) =ᶠ[𝓝 x] J f := by
    have hc := h.1.continuousAt_fderiv hn
    filter_upwards [hc.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem h.2),
      (h.1.of_le (m:=1) (by simp)).eventually (by simp),
      h.1.continuousAt.eventually ((hg.of_le (m:=1) (by simp)).eventually (by simp)),
      eventually_eventually_nhds.mpr hl] with y hy hfy hgy hly
    have hu : (g ∘ f) =ᶠ[𝓝 y] id := hly
    have hm := hu.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp y (hgy.differentiableAt (by simp)) (hfy.differentiableAt (by simp)),
      fderiv_id] at hm
    apply ContinuousLinearMap.ext
    intro b
    have he := DFunLike.congr_fun hm (J f y b)
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at he
    rw [show fderiv ℝ f y (J f y b) = b from hy.self_apply_inverse _] at he
    exact he
  refine ⟨g,hg,hl,hr,hJ.self_of_nhds,?_⟩
  intro u v
  have hK := hJ.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x ((hg.fderiv_right (m:=1) (by simp)).differentiableAt (by simp))
    hd.differentiableAt] at hK
  unfold K
  rw [← hK,ContinuousLinearMap.comp_apply,show fderiv ℝ f x (J f x u) = u from h.2.self_apply_inverse _]

theorem InverseJet.pullback {f g : Z → Z} {x : Z} (h : InverseJet f x g)
    {u : Z → ℝ} (hu : ContDiffAt ℝ 2 u x) (b c : Z) :
    fderiv ℝ (fderiv ℝ (u ∘ g)) (f x) b c =
      fderiv ℝ u x (K f b c x) + fderiv ℝ (fderiv ℝ u) x (J f x b) (J f x c) := by
  rw [OpenPath.hessian_pullback (h.smooth.of_le (by simp))
    (show ContDiffAt ℝ 2 u (g (f x)) by rw [h.left.self_of_nhds]; exact hu),
    h.left.self_of_nhds,h.first,h.second]

#print axioms inverse_exists
#print axioms InverseJet.pullback
end Expo
end PolarVolumes.LocalLift
