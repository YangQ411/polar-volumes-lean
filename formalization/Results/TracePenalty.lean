import Results.TraceMaximum
import Results.TraceAlgebra

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Filter Set Topology Transverse Transverse.Sublevel
open scoped ContDiff
variable {φ ψ : Plane → ℝ} {K : Set Plane} {C O ε : ℝ}

def penal (φ ψ : Plane → ℝ) (C ε : ℝ) (x : Plane) : ℝ :=
  Real.log (lap φ ψ x) - (C+1)*(φ x-ψ x) - ε*φ x

def bound (C O : ℝ) := 2*(C+1)*Real.exp ((C+1)*O)

theorem penal_smooth (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ) (C ε : ℝ) :
    ContDiff ℝ ∞ (penal φ ψ C ε) :=
  ((log_lap_smooth hφ hp hψ hq).sub
    (contDiff_const.mul (hφ.sub hψ))).sub (contDiff_const.mul hφ)

theorem penal_lap (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ)
    (h : ∀ x, -C * lap φ ψ x ≤ lap φ (fun t => Real.log (lap φ ψ t)) x)
    (ε : ℝ) (x : Plane) : lap φ ψ x - 2*(C+1) - 2*ε ≤ lap φ (penal φ ψ C ε) x := by
  have hl := log_lap_smooth hφ hp hψ hq
  unfold penal
  rw [lap_sub φ (hl.sub (contDiff_const.mul (hφ.sub hψ))) (contDiff_const.mul hφ),
    lap_const φ hφ,lap_sub φ hl (contDiff_const.mul (hφ.sub hψ)),
    lap_const φ (hφ.sub hψ),lap_sub φ hφ hψ,lap_self hφ hp]
  linarith [h x]

theorem penal_tendsto (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ)
    (hg : Growth K φ) (hi : (0:Plane) ∈ interior K)
    (hA : ∃ M : ℝ, ∀ x, lap φ ψ x ≤ M)
    (ho : ∀ x y, (φ x - ψ x) - (φ y - ψ y) ≤ O) (hC : 0 ≤ C)
    (he : 0 < ε) : Tendsto (penal φ ψ C ε) (cocompact Plane) atBot := by
  obtain ⟨δ,hδ,R,_,hr⟩ := reference_growth hg hi
  obtain ⟨M,hM⟩ := hA
  have hb : 0 ≤ C+1 := by linarith
  apply tendsto_atBot.mpr
  intro a
  have hn : Tendsto (fun x : Plane => ‖x‖) (cocompact Plane) atTop :=
    tendsto_norm_cocompact_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop
      ((Real.log M + (C+1)*(O - (φ 0 - ψ 0)) + ε*(R-φ 0) - a)/(ε*δ)))] with x hx
  have ht := (div_le_iff₀ (mul_pos he hδ)).mp hx
  unfold penal
  linarith only [ht,Real.log_le_log (lap_pos hφ hp hψ hq x) (hM x),
    mul_le_mul_of_nonneg_left (ho 0 x) hb, mul_le_mul_of_nonneg_left (hr x) he.le]

theorem penal_max (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ)
    (hg : Growth K φ) (hi : (0:Plane) ∈ interior K)
    (hA : ∃ M : ℝ, ∀ x, lap φ ψ x ≤ M)
    (ho : ∀ x y, (φ x - ψ x) - (φ y - ψ y) ≤ O) (hC : 0 ≤ C)
    (h : ∀ x, -C * lap φ ψ x ≤ lap φ (fun t => Real.log (lap φ ψ t)) x)
    (he : 0 < ε) :
    ∃ m : Plane, (∀ x, penal φ ψ C ε x ≤ penal φ ψ C ε m) ∧ lap φ ψ m ≤ 2*(C+1)+2*ε := by
  have hs := penal_smooth hφ hp hψ hq C ε
  obtain ⟨m,hm⟩ := hs.continuous.exists_forall_ge
    (penal_tendsto hφ hp hψ hq hg hi hA ho hC he)
  exact ⟨m,hm,by linarith only [penal_lap hφ hp hψ hq h ε m,lap_nonpos hφ hp hs hm]⟩

theorem trace_bound (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ)
    (hg : Growth K φ) (hi : (0:Plane) ∈ interior K)
    (hA : ∃ M : ℝ, ∀ x, lap φ ψ x ≤ M)
    (ho : ∀ x y, (φ x - ψ x) - (φ y - ψ y) ≤ O) (hC : 0 ≤ C)
    (h : ∀ x, -C * lap φ ψ x ≤ lap φ (fun t => Real.log (lap φ ψ t)) x)
    (x : Plane) : lap φ ψ x ≤ bound C O := by
  obtain ⟨R,hR⟩ := hg.lower
  have hb : 0 ≤ C+1 := by linarith
  let rhs := fun ε : ℝ => (2*(C+1)+2*ε) * Real.exp ((C+1)*O + ε*(φ x+R))
  have hc : Continuous rhs := by unfold rhs; fun_prop
  have hn : Tendsto rhs (𝓝[>] (0:ℝ)) (𝓝 (bound C O)) := by
    simpa only [rhs,bound,mul_zero,zero_mul,add_zero] using
      ((hc.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)).tendsto
  apply ge_of_tendsto hn
  filter_upwards [self_mem_nhdsWithin] with ε he
  have he' : 0 < ε := he
  obtain ⟨m,hm,hu⟩ := penal_max hφ hp hψ hq hg hi hA ho hC h he'
  have hl : 0 ≤ φ m + R := by simpa [dot] using hR m 0 (interior_subset hi)
  have ha : Real.log (lap φ ψ x) ≤ Real.log (lap φ ψ m) + ((C+1)*O + ε*(φ x+R)) := by
    have e := hm x
    unfold penal at e
    linarith only [e,mul_le_mul_of_nonneg_left (ho x m) hb,mul_nonneg he'.le hl]
  have e := Real.exp_le_exp.mpr ha
  rw [Real.exp_add,Real.exp_log (lap_pos hφ hp hψ hq x),
    Real.exp_log (lap_pos hφ hp hψ hq m)] at e
  exact e.trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)

#print axioms penal_max
#print axioms trace_bound
end PolarVolumes.Gap.Trace