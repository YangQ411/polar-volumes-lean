import Results.FMetricRestrict
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


def presc (u ρ : Z4 → ℝ) (t c : ℝ) (y : Z4) := u y + t * ρ y + c

theorem presc_smooth {u ρ : Z4 → ℝ} (t c : ℝ) {y : Z4}
    (hu : ContDiffAt ℝ ∞ u y) (hr : ContDiffAt ℝ ∞ ρ y) :
    ContDiffAt ℝ ∞ (presc u ρ t c) y :=
  (hu.add (contDiffAt_const.mul hr)).add contDiffAt_const

theorem presc_control {V : Patch} {x : Z4} (hx : x ∈ V.dom) (u ρ : Z4 → ℝ)
    (hu : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ u y)
    (hr : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ ρ y) :
    ∃ (U : Patch) (K : ℝ), x ∈ U.dom ∧ U.dom ⊆ V.dom ∧ 0 < K ∧
      ∀ t c : ℝ, t ∈ Icc (0:ℝ) 1 →
      ∀ hL : ∀ y ∈ U.dom, ContDiffAt ℝ ∞ (presc u ρ t c) y,
      ∀ y : U.dom, ∀ i j k, let f := rlift (presc u ρ t c) hL
        ‖ev y (B i (D j f))‖ ≤ K ∧ ‖ev y (D k (B i (D j f)))‖ ≤ K := by
  obtain ⟨M,hM,HM⟩ := fixed_derivatives (V:=V) hx u hu
  obtain ⟨N,hN,HN⟩ := fixed_derivatives (V:=V) hx ρ hr
  obtain ⟨W,hw,ho,hxw⟩ := mem_nhds_iff.mp ((V.op.eventually_mem hx).and (HM.and HN))
  let U : Patch := ⟨W,ho⟩
  have h : U.dom ⊆ V.dom := fun _ hy => (hw hy).1
  refine ⟨U,M+N,hxw,h,add_pos hM hN,?_⟩
  intro t c ht hL y i j k f
  let g : Fn U := rlift u (fun z hz => hu z (h hz))
  let d : Fn U := rlift ρ (fun z hz => hr z (h hz))
  have e : f = g + cn t * d + cn c := by
    apply fn_ext
    intro z
    simp [f,g,d,presc]
  have b (a b : ℂ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ N) : ‖a + (t:ℂ)*b‖ ≤ M+N := by
    refine (norm_add_le _ _).trans (add_le_add ha ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hb
  have hy := (hw y.property).2
  have h₁ := hy.1 (U:=U) h y.property i j k
  have h₂ := hy.2 (U:=U) h y.property i j k
  simp only [e,D,B,map_add,wir_mul,wir_cn,zero_mul,zero_add,add_zero,map_mul,ev_cn]
  exact ⟨b _ _ h₁.1 h₂.1,b _ _ h₁.2 h₂.2⟩

#print axioms presc_control
end PolarVolumes.LocalLift.Calabi