import Results.FCalabiUniform
import Results.FCompactEnergy
import Results.FCalabiScalar
import Results.FCalabiInterior
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}
namespace Metric
variable (m : Metric U)

theorem off_bound {C k K v : ℝ} (hc : 0 < C) (hk : 0 ≤ k) (hv : k * v ≤ k * (2*|K|)) :
    k * v ≤ C + 2*k*(2*|K|) := by
  linarith only [hv,hc,mul_nonneg hk (abs_nonneg K)]

theorem on_bound {C k K v S a : ℝ} (hv : k * v ≤ k * (2*|K|))
    (hn : 0 ≤ S) (h1 : S ≤ C + k * (2 * |K|)) (ha : a ∈ Icc (0:ℝ) 1) :
    a * a * S + k * v ≤ C + 2*k*(2*|K|) := by
  have h : a*a ≤ 1 := by nlinarith only [ha.1,ha.2]
  linarith only [h1,hv,mul_le_mul_of_nonneg_right h hn]

theorem compact_aux (s : Fn U) (A : Set Z4) (hA : IsCompact A)
    (hs : A ⊆ U.dom) (x : U.dom) (hx : (x:Z4) ∈ A) :
    ∃ y : U.dom, (y:Z4) ∈ A ∧ (ev x s).re ≤ (ev y s).re ∧
      (A ∈ 𝓝 (y:Z4) → IsLocalMax (fun z => (fn s z).re) (y:Z4)) := by
  have hc : ContinuousOn (fun z => (fn s z).re) A :=
    Complex.continuous_re.comp_continuousOn ((fn_cont s).mono hs)
  obtain ⟨z,hz,hmax⟩ := hA.exists_isMaxOn ⟨_,hx⟩ hc
  refine ⟨⟨z,hs hz⟩,hz,?_,fun ht => hmax.isLocalMax ht⟩
  rw [ev_fn,ev_fn]
  exact hmax hx

theorem estimate_max (C d k K : ℝ) (hc : 0 < C) (hd : 0 ≤ d)
    (hk : k = C * (C + d + 1)) (r : Fn U) (e : Fn U →+* ℂ) (he : m.Estimates C e)
    (hl : (e r).re ∈ Icc (0:ℝ) 1)
    (hw : ‖e (m.cost r)‖ ≤ d)
    (hm : (e r).re * (e r).re * (e (lower m.G m.H m.P m.q m.Γ)).re +
      (e (m.cost r)).re * (e (energy m.G m.H m.Γ)).re +
      k * (-(2*|K|) + (e (traceGain m.G m.H m.Γ)).re) ≤ 0) :
    (e (energy m.G m.H m.Γ)).re ≤ C + k * (2*|K|) := by
  exact scalar_max C d (2*|K|) _ _ _ _ _ k hc hd hk he.1 he.2.2.1 he.2.2.2
    ((Complex.abs_re_le_norm _).trans hw) hl hm

theorem bound_aux {C d k K : ℝ} (hc : 0 < C) (hd : 0 ≤ d)
    (hk : k = C * (C + d + 1)) (hb : m.Bounds K) (he : ∀ y, m.Estimates C (ev y))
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
    (abs_le.mp (trace_bound K y m.G (hb y).2.2.1)).2 hkp
  by_cases h0 : fn r y = 0
  · have hzero : ev y r = 0 := (ev_fn y r).trans h0
    rw [hzero,Complex.zero_re,zero_mul,zero_mul,zero_add]
    exact off_bound hc hkp hg
  have h1 := m.estimate_max C d k K hc hd hk r (ev y) (he y) (hl y)
    (hw y hz) (m.interior_aux r hr k hkp y K hb (hmax (ht _ hz h0)))
  exact on_bound hg (he y).1 h1 (hl y)

end Metric
end PolarVolumes.LocalLift.Calabi
