import Results.TruncatedVolume
import Results.Rank

/-! Combined conclusions for the actual cone integrals and continuous
flows. The Sasaki metric identification is a distinct open proof. -/

noncomputable section
namespace PolarVolumes.Comparison
open MeasureTheory Set Area Flow Truncation IntermediateField
open scoped Real

variable {ι : Type} [Fintype ι] [Nonempty ι]

def ratio (F : Fan ι) (z : Plane) : ℝ :=
   6 * (2*π)^3 * (volume (metricCut F z)).toReal / π^3

def unit (F : Fan ι) (z : Plane) : ℝ := 6 * (volume (trunc F z 1)).toReal

def direction (z : Plane) : Fin 3 → ℝ := ![3*z 0,3*z 1,3]

def Statement (F : Fan ι) (z : Plane) (r d : ℕ) (orbit : Set T₃) : Prop :=
  z ∈ interior F.body ∧
  (∀ w ∈ F.body, volume (metricCut F z) ≤ volume (metricCut F w) ∧
    (volume (metricCut F z) = volume (metricCut F w) ↔ w = z)) ∧
  (∀ w ∈ F.body, volume (trunc F z 1) ≤ volume (trunc F w 1) ∧
    (volume (trunc F z 1) = volume (trunc F w 1) ↔ w = z)) ∧
  unit F z = 2*F.polarArea z ∧ ratio F z = 2*F.polarArea z/27 ∧
  ℚ⟮unit F z⟯ = ℚ⟮F.polarArea z⟯ ∧ ℚ⟮ratio F z⟯ = ℚ⟮F.polarArea z⟯ ∧
  IsIntegral ℚ (ratio F z) ∧ Module.finrank ℚ ℚ⟮ratio F z⟯ = d ∧
  closure (range (flow (direction z))) = orbit ∧
  Nonempty (ChartedSpace (Fin r → ℝ) (closure (range (flow (direction z))))) ∧
  d ≠ 2^(r-1)

theorem package (F : Fan ι) (z : Plane) (r d : ℕ) (orbit : Set T₃)
    (hz : z ∈ interior F.body)
    (hm : ∀ w ∈ interior F.body, F.polarArea z ≤ F.polarArea w ∧
        (F.polarArea z = F.polarArea w ↔ w = z))
    (hd : Module.finrank ℚ ℚ⟮F.polarArea z⟯ = d) (hd' : 0 < d)
    (ho : closure (range (flow (direction z))) = orbit)
    (hr : Nonempty (ChartedSpace (Fin r → ℝ) (closure (range (flow (direction z))))))
    (hne : d ≠ 2^(r-1)) : Statement F z r d orbit := by
  have eq : ℚ⟮ratio F z⟯ = ℚ⟮F.polarArea z⟯ := by
    rw [show ratio F z = F.polarArea z * algebraMap ℚ ℝ (2/27) by
      unfold ratio; rw [metric_factor F z hz]; norm_num; ring]
    exact adjoin_simple_mul_algebraMap _ _ (by norm_num)
  have deg : Module.finrank ℚ ℚ⟮ratio F z⟯ = d := by rw [eq,hd]
  refine ⟨hz,?_,minimum_transfer F z hz 1 (by norm_num) hm,unit_factor F z hz,
    metric_factor F z hz,?_,eq,?_,deg,ho,hr,hne⟩
  · simp_rw [metric_eq]
    exact minimum_transfer F z hz (1/6) (by norm_num) hm
  · rw [show unit F z = F.polarArea z * algebraMap ℚ ℝ 2 by
      unfold unit; rw [unit_factor F z hz]; norm_num; ring]
    exact adjoin_simple_mul_algebraMap _ _ (by norm_num)
  · have : FiniteDimensional ℚ ℚ⟮ratio F z⟯ := Module.finite_of_finrank_pos (deg.symm ▸ hd')
    let v : ℚ⟮ratio F z⟯ := ⟨_,mem_adjoin_simple_self _ _⟩
    exact (IntermediateField.isIntegral_iff (x := v)).mp (Algebra.IsIntegral.isIntegral v)

theorem pentagon : ∃ z, Statement PentagonGeometry.fan z 3 11 univ := by
  obtain ⟨z,hz,_,_,_,_,hm,indep,_,_,hd⟩ := PentagonGeometry.attained
  exact ⟨z,package _ _ _ _ _ hz hm hd (by decide)
    (pentagon_closure _ _ indep) (pentagon_charts _ _ indep) (by decide)⟩

theorem hexagon :
    ∃ t ∈ Ioo (0:ℝ) 1, HexagonExact.poly t = 0 ∧
      Statement HexagonFan.fan ![1,3*t] 2 3 diagonal ∧
      ratio HexagonFan.fan ![1,3*t] = (20+52*t-20*t^2)/243 := by
  obtain ⟨t,ht,_,he,hz,hv,hm⟩ := HexagonExact.polarMinimum.1
  have hi := HexagonToric.irrationalRoot t he
  refine ⟨t,ht,he,package _ _ _ _ _ hz ?_ ?_ (by decide) ?_ ?_ (by decide),?_⟩
  · rw [hv]; exact hm
  · rw [hv]; exact HexagonExact.valueDegree t he
  · have e : direction ![1,3*t] = ![3,9*t,(3:ℝ)] := by
      funext i; fin_cases i <;> simp [direction] <;> ring
    rw [e]; exact hexagon_closure t hi
  · have e : direction ![1,3*t] = ![3,9*t,(3:ℝ)] := by
      funext i; fin_cases i <;> simp [direction] <;> ring
    rw [e]; exact hexagon_charts t hi
  · unfold ratio
    rw [metric_factor _ _ hz,hv,HexagonExact.value]
    ring

end PolarVolumes.Comparison
