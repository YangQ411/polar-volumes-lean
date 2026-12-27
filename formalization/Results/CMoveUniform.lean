import Results.CMoveIdentify
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}


/-- In particular, one bound and one common neighborhood suffice for all
derivatives through order six in all 25 slots of the true perturbation. -/
theorem actual_uniform (ht : Test V χ) {C : Z → Block} (hc : SmoothCoeff V C) (s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝 (0:Z),
      ∀ i j : Option Idx, ∀ n : ℕ, n ≤ 6 →
        ‖iteratedFDeriv ℝ n (fun t => actual C s χ t i j) h‖ ≤ B := by
  have he := (actual_family ht hc s).2.1
  let A := fun p : Option Idx × Option Idx × Fin 7 =>
    ‖iteratedFDeriv ℝ p.2.2.val (fun t => actual C s χ t p.1 p.2.1) 0‖ + 1
  obtain ⟨M,hM⟩ := (finite_range A).bddAbove
  have hb : ∀ i j : Option Idx, ∀ n : Fin 7, ∀ᶠ h in 𝓝 (0:Z),
      ‖iteratedFDeriv ℝ n.val (fun t => actual C s χ t i j) h‖ ≤ max 0 M := by
    intro i j n
    have hn : n.val ≤ 6 := by omega
    have ha := hM (mem_range_self (f:=A) (i,j,n))
    exact ((he i j).continuousAt_iteratedFDeriv (k:=n.val) (by exact_mod_cast hn)).norm.eventually
      (ge_mem_nhds (lt_of_lt_of_le (lt_add_one _) (ha.trans (le_max_right 0 M))))
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  filter_upwards [eventually_all.mpr (fun i =>
    eventually_all.mpr (fun j => eventually_all.mpr (hb i j)))] with h hh
  exact fun i j n hn => hh i j ⟨n,by omega⟩

#print axioms actual_uniform

end PolarVolumes.LocalLift.Sobolev.Dirichlet
