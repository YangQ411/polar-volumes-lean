import Extremal.TraceJet
import Extremal.TraceKilling
noncomputable section
namespace Extremal
open Set Filter Geo Geo.Transport Geo.Extend Geo.Transport.Window P3A P2B P3
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 11000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1400

variable {X Z V K : Type} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedSpace ℝ Z]
  [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z] [ChartedSpace Z X]
  [IsManifold 𝓘(ℝ,Z) ∞ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {p : X}
  {b : E 3} {r : X → ℝ} {q : Reference Z X K V b r}
  (h : q.Aligned p) (s : RawSide h.base)

variable {i : K} (hp : p ∈ (q.w i).c.source)

include hp in
theorem nab_frame (C : Fwd.Warp.Conn V) (v : Z) :
    let e := std Z p
    let f := q.w i
    nab C (negField q i (normal s)) (f.c p) (e.D f p v) =
      e.D f p (leg s (s.F.symm v).2.2) := by
  let e := std Z p
  let f := q.w i
  have he : p ∈ e.c.source := mem_chart_source _ _
  have ht := (q.change e he i hp).complex
  have ds : DifferentiableAt ℝ (fun x => f.speed x (normal s)) (f.c p) :=
    ((f.smoothSpeed q.joint (f.c.map_source hp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have d := (((q.laws i p hp).smoothJ.differentiableAt (by simp)).hasFDerivAt.clm_apply ds.hasFDerivAt).neg
  have hz : f.speed (f.c p) (normal s) = 0 := speed_zero h s i hp
  have hv : fderiv ℝ (fun x => f.speed x (normal s)) (f.c p) (e.D f p v) =
      e.D f p (leg s (Complex.I * (s.F.symm v).2.2)) := speed_jet h s i hp v
  change (fderiv ℝ (fun z => -((q.P i).J z (f.speed z (normal s)))) (f.c p) +
    C (f.c p) (-((q.P i).J (f.c p) (f.speed (f.c p) (normal s))))) (e.D f p v) = _
  erw [d.fderiv]
  have hz' : f.speed ((q.w i).c p) (normal s) = 0 := hz
  simp only [add_apply,neg_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,hz,hz',map_zero,neg_zero,add_zero,hv]
  change -((q.P i).J ((q.w i).c p) (e.D (q.w i) p (leg s (Complex.I * (s.F.symm v).2.2)))) = _
  rw [ht]
  change -(e.D f p ((q.fields (std Z p)).J (chartAt Z p p) _)) = _
  rw [h.complex,← map_neg,leg_complex]

include hp in
theorem div_frame (C : Fwd.Warp.Conn V) [FiniteDimensional ℝ V] :
    div C (negField q i (normal s)) ((q.w i).c p) = 2 := by
  let e := std Z p
  let f := q.w i
  let U := e.D f p
  let D := f.D e p
  have he : p ∈ e.c.source := mem_chart_source _ _
  have l₁ : Function.LeftInverse D U := e.left f he hp
  have l₂ : Function.LeftInverse U D := f.left e hp he
  let P : V →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ (E 2) ℂ).comp
    ((ContinuousLinearMap.snd ℝ (E 2) sideDisk).comp (s.F.symm.toContinuousLinearMap.comp D))
  let B : ℂ →L[ℝ] V := U.comp (leg s)
  have h₁ : P.toLinearMap.comp B.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    change (s.F.symm (D (U (leg s z)))).2.2 = z
    rw [l₁ (leg s z)]
    change (s.F.symm (s.F (0,0,z))).2.2 = z
    rw [s.F.symm_apply_apply]
  have h₂ : (nab C (negField q i (normal s)) (f.c p)).toLinearMap =
      B.toLinearMap.comp P.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    have h' : nab C (negField q i (normal s)) (f.c p) (U (D v)) =
        U (leg s (s.F.symm (D v)).2.2) := nab_frame h s hp C (D v)
    rw [l₂ v] at h'
    exact h'
  change LinearMap.trace ℝ V (nab C (negField q i (normal s)) (f.c p)).toLinearMap = 2
  rw [h₂,LinearMap.trace_comp_comm',h₁,LinearMap.trace_id,Complex.finrank_real_complex]
  norm_num

end Extremal
