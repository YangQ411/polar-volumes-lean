import Extremal.Trace
import Extremal.Topology
import Extremal.Measure
import Extremal.Reeb
import Extremal.Polygon
noncomputable section
open MeasureTheory Set Geo Geo.Forward P2B P3A
open scoped IntermediateField Real
namespace Extremal
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 90000
set_option maxRecDepth 3200

theorem universal (k : ℕ) (v : ℝ) (hv : Realized k v) : Estimate k v := by
  obtain ⟨M,tM,mM,cM,J,D,g,ξ,η,a,b,ν,he,rfl⟩ := hv
  obtain ⟨h,_,_,⟨d,hf,red⟩,_⟩ := applyEligible he
  let _ := h.action
  let _ := h.coneAction
  let _ := h.count
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  obtain ⟨W,H⟩ := red.1
  obtain ⟨L,hb,hl,hd⟩ := height h d hf H
  have hm : Measurable (coords ∘ h.μ d) := (coordinates_cont.comp H.cont).measurable
  have hp : Pushed (Mass.cm ν) (h.μ d) W := pushforward h d W H
  have hr := minimum h d H hd
  exact transfer (polygon H.out.link.toPolyhedral hb hl hm hp hr).2.2 (topology h d H)

theorem extremality (k : ℕ) :
    (∀ v, Realized k v → IsAlgebraic ℚ v ∧ Module.finrank ℚ ℚ⟮v⟯ ≤ 2*k^2+k+1) ∧
    (∃ v, Realized k v ∧ IsAlgebraic ℚ v ∧ Module.finrank ℚ ℚ⟮v⟯ = 2*k^2+k+1) ∧
    IsGreatest (degrees k) (2*k^2+k+1) :=
  ⟨universal k,attainment k,greatest (universal k)⟩

end Extremal
#print axioms Extremal.extremality