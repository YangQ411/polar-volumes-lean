import Results.GPathPolygon
import Results.HSeed
noncomputable section
namespace PolarVolumes.Plus
open Area Transverse Set Transverse.Input LocalLift TraceRef
open PentagonToric (Vec)
open scoped ContDiff Matrix
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 30000
set_option synthInstance.maxHeartbeats 500000

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
    (ht : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

/-- Run both paths at any admissible minimizer without any prior degree test. -/
theorem paths (hg : GoodCone.good v F.next) (hz : z ∈ interior F.body)
    (hm : IsMinOn F.polarArea (interior F.body) z) :
    PolygonPathII ht hv z := by
  have T := Input.target F v hv hz hm
  have h0 := entropy_start ht hv hz hg T
  have ha := finite_atlas v F z hv hz hg
  have ho := entropy_open ht hv hz T h0 ha.realized
  have hb := Residual.bounded v F z hv hz hg
  have hr := global_trace v F z hv hz (fan_trace v F z hv hz hb)
  have f := polygon_path_I ht hv hz ho (fun D hd => fixed_metric ht hv hz D hd hg hr)
  exact polygon_path_II ht hv hz f
    (fun D hd _ hδ => fixed_metric_II ht hv hz D hd hg hr hδ.1 hδ.2)

include ht hv in
theorem terminal (hg : GoodCone.good v F.next) (hz : z ∈ interior F.body)
    (hm : IsMinOn F.polarArea (interior F.body) z) :
    Nonempty (Label.Data v F z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,D,_⟩ := paths ht hv hg hz hm
  exact ⟨D⟩

#print axioms paths
#print axioms terminal
end PolarVolumes.Plus
