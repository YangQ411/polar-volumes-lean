import Results.GCalabiCost
import Results.GCalabiEnergy
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}
namespace Metric
variable (m : Metric U)

theorem bound_aux_II {C d k K : ℝ} (hc : 0 < C) (hd : 0 ≤ d)
    (hk : k = C * (C + d + 1)) {t : ℝ} (hb : m.BoundsII K t) (he : ∀ y, m.Estimates C (ev y))
    (r : Fn U) (hr : star r = r) (A : Set Z4) (hA : IsCompact A)
    (hs : A ⊆ U.dom) (hl : ∀ y : U.dom, (ev y r).re ∈ Icc (0:ℝ) 1)
    (ht : ∀ y ∈ A, fn r y ≠ 0 → A ∈ 𝓝 y)
    (hw : ∀ y : U.dom, (y:Z4) ∈ A → ‖ev y (m.cost r)‖ ≤ d)
    (x : U.dom) (hx : (x:Z4) ∈ A) :
    (ev x (m.aux r k)).re ≤ C + 2*k*(2*|K|) := by
  have hkp : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨y,hz,hxy,hmax⟩ := compact_aux (m.aux r k) A hA hs x hx
  apply hxy.trans
  rw [m.aux_eval r hr]
  have hg := mul_le_mul_of_nonneg_left
    (abs_le.mp (trace_bound K y m.G (hb.2 y).2.2.1)).2 hkp
  by_cases h0 : fn r y = 0
  · have hzero : ev y r = 0 := (ev_fn y r).trans h0
    rw [hzero,Complex.zero_re,zero_mul,zero_mul,zero_add]
    exact off_bound hc hkp hg
  have h1 := m.estimate_max C d k K hc hd hk r (ev y) (he y) (hl y)
    (hw y hz) (m.interior_aux_II r hr k hkp y K t hb (hmax (ht _ hz h0)))
  exact on_bound hg (he y).1 h1 (hl y)

end Metric

theorem interior_estimate_II : InteriorEstimateII := by
  intro U K x hx
  obtain ⟨r,A,hr,hA,hs,hxA,hx',hl,ht⟩ := cutoff x hx
  obtain ⟨d,hd,hw⟩ := cost_bound_II K r A hA hs
  obtain ⟨C,hc,he⟩ := Metric.estimates_uniform_II U K
  let k := C * (C + d + 1)
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨A ∩ {z | 1/2 < (fn r z).re}, inter_mem hxA hx',
    C * (4 * (C + 3*k*(2*|K|))) + 1, by positivity,?_⟩
  intro m t hb y hy i j l
  have h := m.bound_aux_II hc hd (k:=k) rfl hb (he m t hb) r hr A hA hs hl ht (hw m t hb) y hy.1
  rw [m.aux_eval r hr] at h
  have hu : 1/2 < (ev y r).re := by rw [ev_fn];exact hy.2
  exact scalar_near _ _ _ _ _ _ _ _ hc hd (by positivity) rfl (he m t hb y).1 hu
    (trace_bound K y m.G (hb.2 y).2.2.1) h ((he m t hb y).2.1 i j l)

#print axioms interior_estimate_II
end PolarVolumes.LocalLift.Calabi
