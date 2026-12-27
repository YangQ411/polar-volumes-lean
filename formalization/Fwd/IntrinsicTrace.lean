import Fwd.IntrinsicCurve
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Fwd.Warp
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 32768
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {g : Metric V} {C : Conn (T V)} {x : V}


def RicciFlat (C : Conn (T V)) (p : T V) [FiniteDimensional ℝ V] : Prop :=
  ∀ a b : T V, ∃ K : T V →ₗ[ℝ] T V,
    (∀ u, K u = coneCurve C p u a b) ∧ LinearMap.trace ℝ (T V) K = 0

def Einstein (g : Metric V) (C : Conn (T V)) (x : V) [FiniteDimensional ℝ V] : Prop :=
  ∀ y w : V, ∃ B : V →ₗ[ℝ] V,
    (∀ u, B u = curve (gamma C) x u y w) ∧ LinearMap.trace ℝ V B = 4 * g x y w

variable [FiniteDimensional ℝ V]
def block (K : T V →ₗ[ℝ] T V) : V →ₗ[ℝ] V :=
  ((LinearMap.snd ℝ ℝ V).comp K).comp (LinearMap.inr ℝ ℝ V)

theorem blockTrace (K : T V →ₗ[ℝ] T V)
    (h : (K rad).1 = 0) (tr : LinearMap.trace ℝ (T V) K = 0) :
    LinearMap.trace ℝ V (block K) = 0 := by
  let a := (LinearMap.fst ℝ ℝ V).comp K
  let b := (LinearMap.snd ℝ ℝ V).comp K
  let inc := LinearMap.inr ℝ ℝ V
  have e : K = a.smulRight rad + inc.comp b := by
    apply LinearMap.ext
    intro u
    simp [a,b,inc,rad]
  rw [e,map_add,LinearMap.trace_smulRight,LinearMap.trace_comp_comm'] at tr
  change (K rad).1 + LinearMap.trace ℝ V (block K) = 0 at tr
  rwa [h,zero_add] at tr

theorem einstein (h : Cone s g C) (hx : x ∈ s) (hd : Module.finrank ℝ V = 5)
    (hr : RicciFlat C (leaf x)) : Einstein g C x := by
  intro y w
  obtain ⟨K,hK,htr⟩ := hr (hor y) (hor w)
  let α := (g x w).toLinearMap
  have he (u) : α u = g x u w := h.symm _ hx _ _
  have t : LinearMap.trace ℝ V (block K) = 0 :=
    blockTrace K (by rw [hK]; exact radialCurve h hx y w) htr
  refine ⟨block K + α y • LinearMap.id - α.smulRight y,?_,?_⟩
  · intro u
    change (K (hor u)).2 + α y • u - α u • y = _
    rw [hK,gauss h hx,he,he]
    abel
  · rw [← he]
    exact PolarVolumes.Analytic.Levi.Kaehler.trace_gauss _ t hd y α

#check blockTrace
#print axioms blockTrace
#check einstein
#print axioms einstein
end Fwd.Warp
