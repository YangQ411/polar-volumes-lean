import Results.GCalabiBounds
import Results.GCalabiTrace
import Results.GCalabiMax
import Results.GCalabiFamily
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

open OpenPath Expo
theorem path_II_uniform_lip : PathCompact.UniformLipII := by
  intro V φ ρ f t c δ C hV hδ hC href ht hf x hx
  let u := fun y => Real.log (determinant (complexHess φ y)) + ρ y
  let v := fun y => 3 * φ y
  let V' : Patch := ⟨V,hV⟩
  have hu : ∀ y ∈ V, ContDiffAt ℝ ∞ u y :=
    fun y hy => (smooth_logref (href y hy).1 (href y hy).2.2).add (href y hy).2.1
  have hv : ∀ y ∈ V, ContDiffAt ℝ ∞ v y :=
    fun y hy => contDiffAt_const.mul (href y hy).1
  obtain ⟨U,K,hxU,_,hK,H⟩ := family_bound_II (V:=V') (x:=x) hx u v hu hv hδ hC
  obtain ⟨S,hS,L,hL,hest⟩ := interior_estimate_II U K x hxU
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (U.op.mem_nhds hxU) hS)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds _ hr, max (8*K) (4*(8*(4*K*L))),
    by positivity,?_⟩
  intro n
  obtain ⟨m,hm,e⟩ := H (t n) (c n) (ht n) (f n) (by
    intro y hy
    obtain ⟨hsm,_,ha,hd,htr,he⟩ := hf n y hy
    refine ⟨hsm,ha,hd,htr,?_⟩
    rw [he]
    unfold presc u v
    ring)
  exact bounded_trace_II m (f n) hm hK.le hL.le e (fun _ hy => (hb hy).1)
    (convex_ball x r) (fun y hy => hest m _ hm y (hb hy).2)

#print axioms path_II_uniform_lip
end PolarVolumes.LocalLift.Calabi
