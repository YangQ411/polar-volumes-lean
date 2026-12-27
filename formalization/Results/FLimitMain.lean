import Results.FLimitRatio
import Results.FLimitConvex
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)


include H in
/-- A smooth compatible solution of the fixed-chart determinant equation
gives an admissible normalized solution in the original labelled class. -/
theorem reconstruct_first_limit
    (hr : EntropyReference height hv T.target φ₀ p₀)
    (w : Plane → ℝ)
    (hs : ∀ i, ContDiffOn ℝ ∞ (w ∘ A.proj i) (A.U i))
    (t c : ℝ)
    (hdet : ∀ x, jacobian (baseGrad (fun y => φ₀ y + w (p₀ y))) x / jacobian p₀ x =
       Real.exp (t * ricci φ₀ p₀ x + c)) :
    ∃ f p, Primal (body v z) f p ∧ Normalized f φ₀ p₀ ∧
      First φ₀ p p₀ t c ∧ Reconstructed height hv T.target f p := by
  obtain ⟨u,hu,he⟩ := H.smooth_extension hs
  obtain ⟨dh,dk,hd,b,hφ,hp⟩ := hr
  let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height T.target.compact
  let Y := move (baseFlux (invM v F z (fun _ => 0)) u)
  let f (x) := U.ψ x - b + u (U.q x)
  let p := Y ∘ U.q
  have hg : ∀ x, HasFDerivAt f (cot (p x)) x :=
    moved_gradient hv (fun _ => 0) dk hd U rfl b hu
  have he' : (fun y => φ₀ y + w (p₀ y)) = f := by
    funext x
    change φ₀ x + w (p₀ x) = U.ψ x - b + u (U.q x)
    rw [he (interior_subset (U.mem x)),hp]
    exact congrArg (fun y => y + w (U.q x)) (congrFun hφ x)
  rw [he',baseGrad_of_cot hg] at hdet
  have hJ (x) : 0 < jacobian p x :=
    by
      rw [(div_eq_iff (T.reference.det_pos x).ne').mp (hdet x)]
      exact mul_pos (Real.exp_pos _) (T.reference.det_pos x)
  obtain ⟨hY,R,hR⟩ := smooth_move hv (fun _ => 0) dk hd hu
  have hreg : ContDiff ℝ ∞ p := contDiff_iff_contDiffAt.mpr fun x =>
    (hY _ (interior_subset (U.mem x))).comp x (TraceRef.smooth_inverse U).contDiffAt
  have hG := compact_growth_add T.target (U.primal.shift b) u hu.continuous
  have P : Primal (body v z) f p := convex_from_growth T.target.inside hG hg hreg hJ
  have hpath : First φ₀ p p₀ t c := fun x => by rw [hdet,Real.log_exp]
  obtain ⟨m,hm,hbound⟩ := ratio_margin T t c
  have hpos : ∀ q ∈ body v z, 0 < jacobian Y q := by
    apply transport_positive T.target U.primal hY m hm
    intro x
    have e : jacobian p₀ x = jacobian U.q x := congrArg (fun q => jacobian q x) hp
    rw [show Y ∘ U.q = p from rfl,← e,hdet]
    exact hbound x
  obtain ⟨d,hn⟩ := normalize_shift_first T.target T.reference P
  refine ⟨_,p,P.shift d,hn,hpath,?_⟩
  have hf : (fun x => f x - d) = (fun x => U.ψ x - (b+d) + u (U.q x)) := by
    funext x
    dsimp [f]
    ring
  rw [hf]
  apply rebuild height hv T.target (fun _ => 0) (fun _ => 0) dh dk hd (b+d)
    u hu Y hY hpos R (fun i y h => (hR i y h).1) (fun i y h => (hR i y h).2)
  have h := P.shift d
  rw [hf] at h
  exact h

#print axioms reconstruct_first_limit
end PolarVolumes.LocalLift
