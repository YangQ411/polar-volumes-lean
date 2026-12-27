import Results.FCalabiMax
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

theorem interior_estimate : InteriorEstimate := by
  intro U K x hx
  obtain ⟨r,A,hr,hA,hs,hxA,hx',hl,ht⟩ := cutoff x hx
  obtain ⟨d,hd,hw⟩ := cost_bound K r A hA hs
  obtain ⟨C,hc,he⟩ := Metric.estimates_uniform U K
  let k := C * (C + d + 1)
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨A ∩ {z | 1/2 < (fn r z).re}, inter_mem hxA hx',
    C * (4 * (C + 3*k*(2*|K|))) + 1, by positivity,?_⟩
  intro m hb y hy i j l
  have h := m.bound_aux hc hd (k:=k) rfl hb (he m hb) r hr A hA hs hl ht (hw m hb) y hy.1
  rw [m.aux_eval r hr] at h
  have hu : 1/2 < (ev y r).re := by rw [ev_fn];exact hy.2
  exact scalar_near _ _ _ _ _ _ _ _ hc hd (by positivity) rfl (he m hb y).1 hu
    (trace_bound K y m.G (hb y).2.2.1) h ((he m hb y).2.1 i j l)

#print axioms interior_estimate
end PolarVolumes.LocalLift.Calabi
