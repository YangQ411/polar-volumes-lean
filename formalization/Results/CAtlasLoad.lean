import Results.CAtlasFinite
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 360000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
  {A : Cover I Z4 Plane} {α : ℝ}

theorem Genuine.load_mem (H : Genuine v z A) (hk : IsCompact (body v z))
    (ha : 0 < α) (g : A.ZeroSpace α) :
    MemLp (descend g) 2 (volume.restrict (body v z)) := by
  have hc := H.descent ha g
  apply (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable hk.measurableSet)).mpr
  exact (hc.pow 2).integrableOn_compact hk

def Genuine.load (H : Genuine v z A) (hk : IsCompact (body v z))
    (ha : 0 < α) (g : A.ZeroSpace α) : Model.L (body v z) ℝ :=
  (H.load_mem hk ha g).toLp _

theorem Genuine.load_eq (H : Genuine v z A) (hk : IsCompact (body v z))
    (ha : 0 < α) (g : A.ZeroSpace α) :
    ⇑(H.load hk ha g) =ᵐ[volume.restrict (body v z)] descend g :=
  (H.load_mem hk ha g).coeFn_toLp

#print axioms Genuine.load_eq
end PolarVolumes.LocalLift
