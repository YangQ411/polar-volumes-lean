import Results.EntropyPull
import Results.TraceBasis

noncomputable section
namespace PolarVolumes.TraceRef
open Area Gap RealTrace Set Matrix Transverse
open PentagonToric (Vec)
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem global_trace (v : ι → Vec) (F : Fan ι) (z : Plane)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body) (ht : UniformNormalTrace v F z) :
    GlobalTrace v F z := by
  obtain ⟨C,hC,hn⟩ := ht
  refine ⟨C,hC,?_⟩
  intro f g a σ t c eg matchLabels hf pf pg hσ htime he x
  obtain ⟨B,p,q,hp,hq,h,d⟩ := normal_frame hf pf eg.smooth pg x
  let N := Residual.rows F z
  have hN := Residual.full_rank v F z hv (Transverse.compact F v hv z hz)
  have labels : ∃ y ∈ interior (body v z),
      ell (dualRows B N) a (g ∘ B) (B.symm x) = Residual.labels v z y := by
    rw [ell_pull B eg.smooth,B.apply_symm_apply]
    exact matchLabels x
  have b := hn (f ∘ B) (g ∘ B) (dualRows B N) a (B.symm x) p q σ t _
    (eg.pull B) (row_inj B N hN) (row_range B N) labels (hf.comp B.contDiff)
    (positive_pull B hf pf) (positive_pull B eg.smooth pg) h d hp hq hσ htime
    (path_pull B hf pf eg.smooth pg he)
  rw [lap_log_pull B hf pf eg.smooth pg, lap_pull B hf eg.smooth,
    Function.comp_apply,Function.comp_apply,B.apply_symm_apply] at b
  exact b

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem global_pentagon (z : Plane) (hz : z ∈ interior PentagonGeometry.fan.body) :
    GlobalTrace PentagonToric.ray PentagonGeometry.fan z :=
  global_trace _ _ _ GoodCone.Pentagon.dual_eq hz (pentagon_trace z hz)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem global_hexagon (z : Plane) (hz : z ∈ interior HexagonFan.fan.body) :
    GlobalTrace HexagonToric.ray HexagonFan.fan z :=
  global_trace _ _ _ GoodCone.Hexagon.dual_eq hz (hexagon_trace z hz)

#print axioms global_pentagon
#print axioms global_hexagon
end PolarVolumes.TraceRef
