import Results.FMetricFamily
import Results.FMetricTrace
import Results.EExpoActual
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


open OpenPath Expo
theorem smooth_logref {u : Z4 → ℝ} {x : Z4} (hu : ContDiffAt ℝ ∞ u x)
    (hD : 0 < determinant (complexHess u x)) :
    ContDiffAt ℝ ∞ (fun y => Real.log (determinant (complexHess u y))) x := by
  have d := (hu.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  have he (v w : Z4) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ u) y v w) x :=
    (d.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hb : SmoothBlock (complexHess u) x :=
    ⟨contDiffAt_const.mul ((he _ _).add (he _ _)),
     contDiffAt_const.mul ((he _ _).add (he _ _)),
     contDiffAt_const.mul ((he _ _).add (he _ _)),
     contDiffAt_const.mul ((he _ _).sub (he _ _))⟩
  exact hb.det.log hD.ne'

/-- The smooth matrix interior estimate gives uniform local Lipschitz control
of the real Laplacian of the supplied potentials on the original patch. -/
theorem to_uniform_lip (h : InteriorEstimate) : PathCompact.UniformLip := by
  intro V φ ρ f t c δ C hV hδ hC href ht hf x hx
  let u := fun y => Real.log (determinant (complexHess φ y))
  let V' : Patch := ⟨V,hV⟩
  obtain ⟨U,K,hxU,_,hK,H⟩ := family_bound (V:=V') (x:=x) hx u ρ
    (fun y hy => smooth_logref (href y hy).1 (href y hy).2.2)
    (fun y hy => (href y hy).2.1) hδ hC
  obtain ⟨S,hS,L,hL,hest⟩ := h U K x hxU
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (U.op.mem_nhds hxU) hS)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds _ hr, max (8*K) (4*(8*(4*K*L))),
    by positivity,?_⟩
  intro n
  obtain ⟨m,hm,e⟩ := H (t n) (c n) (ht n) (f n) (fun y hy => ⟨(hf n y hy).1,(hf n y hy).2.2⟩)
  exact bounded_trace m (f n) hm hK.le hL.le e (fun _ hy => (hb hy).1)
    (convex_ball x r) (fun y hy => hest m hm y (hb hy).2)

#print axioms to_uniform_lip
end PolarVolumes.LocalLift.Calabi