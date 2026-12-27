import Results.EPrimalRay
import Results.DInverseMain
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)


def displacement (v : ι → Vec) (F : Fan ι) (z : Plane) (k : Plane → Plane)
    (u : A.TwoSpace α) := baseFlux (invM v F z k) (jetValue u)

lemma displacement_smul (u : A.TwoSpace α) (s : ℝ) (q : Plane) :
    displacement v F z k (s • u) q = s • displacement v F z k u q := by
  have he : jetValue (s • u) = s • jetValue u := by
    funext y
    rw [jetValue,map_smul,descend_smul]
    rfl
  rw [displacement,displacement,he,baseFlux,baseFlux,← Matrix.mulVec_smul]
  congr 1
  funext i
  simp only [baseGrad,Pi.smul_apply]
  by_cases hs : s = 0
  · simp [hs]
  rw [fderiv_const_smul_field]
  rfl

include hv dk hd ha H in
theorem perturbed_primal (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (b : ℝ) (u : A.TwoSpace α)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      0 < jacobian (move (displacement v F z k (t • u)) ∘ U.q) x) :
    Primal (body v z) (fun y => U.ψ y - b + jetValue u (U.q y))
      (move (displacement v F z k u) ∘ U.q) := by
  let w := displacement v F z k u ∘ U.q
  have hw : Differentiable ℝ w := fun x =>
    (jet_flux_diff hv dk hd H ha u (U.mem x)).comp x (U.differentiable_q x)
  refine primal_ray (U.primal.shift b) w (jetValue u ∘ U.q) hw ?_ ?_
    ‖A.inclusion α u‖ (fun x => descend_bound _ _)
  · intro t x
    have he := flux_gradient hv k dk hd U hU b (t • u) H ha x
    change HasFDerivAt (fun y => U.ψ y - b + jetValue (t • u) (U.q y))
      (cot (U.q x + displacement v F z k (t • u) (U.q x))) x at he
    simp only [displacement_smul,jetValue,map_smul,descend_smul] at he
    exact he
  · intro t ht x
    have he := hp t ht x
    simp only [Function.comp_def,move,displacement_smul] at he
    exact he

include H ha T in
theorem mean_preserved {f : Plane → ℝ} {p : Plane → Plane}
    (P : Primal (body v z) f p) (hn : Normalized f φ₀ p₀)
    (u : A.TwoSpace α) (hm : (∫ x, jetValue u (p x) ∂jacMeasure p₀) = 0) :
    Normalized (fun x => f x + jetValue u (p x)) φ₀ p₀ := by
  let : IsFiniteMeasure (jacMeasure p₀) := ⟨by rw [T.reference.total T.target]; exact T.target.compact.measure_lt_top⟩
  have hr (x : Plane) : p x ∈ body v z :=
    interior_subset (by rw [← P.image T.target]; exact mem_range_self x)
  have hi : Integrable (fun x => jetValue u (p x)) (jacMeasure p₀) :=
    Integrable.of_bound ((H.descent ha (A.inclusion α u)).comp_continuous P.jac.continuous hr).aestronglyMeasurable
      ‖A.inclusion α u‖ (Eventually.of_forall fun x => descend_bound _ _)
  exact (normalized_increment T.target T.reference P hn hi).mpr hm

#print axioms displacement_smul
#print axioms perturbed_primal
#print axioms mean_preserved
end PolarVolumes.LocalLift
