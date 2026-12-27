import Results.PolarArea

/-! Blow-up of the one-sided polar area, including at vertices where both
slacks of the selected summand may vanish simultaneously. -/

namespace PolarVolumes.Area.Fan
open Set Filter

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem boundary (F : Fan ι) (z : Plane) (hz : z ∈ frontier F.body) :
    Tendsto F.polarArea (nhdsWithin z (interior F.body)) atTop := by
  have hclosed : IsClosed F.body := (finite_range F.p).isClosed_convexHull ℝ
  have hbody := (F.mem_body_iff z).mp (hclosed.closure_eq ▸ hz.1)
  have hnot : ¬ ∀ i, 0 < F.slack i z :=
    fun h => hz.2 ((F.interior_iff z).mpr h)
  obtain ⟨i,hi⟩ := not_forall.mp hnot
  have hzero : F.slack i z = 0 := le_antisymm (le_of_not_gt hi) (hbody i)
  apply tendsto_atTop.2
  intro b
  have hc : Continuous (fun v => b * 2 * (F.slack (F.prev i) v * F.slack i v)) := by
    unfold slack dot
    fun_prop
  have hn : ∀ᶠ v in nhdsWithin z (interior F.body),
      b * 2 * (F.slack (F.prev i) v * F.slack i v) < wedge (F.u (F.prev i)) (F.u i) :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa [hzero] using F.pos i))
  filter_upwards [self_mem_nhdsWithin, hn] with v hv hh
  have hp := (F.interior_iff v).mp hv
  rw [F.area_formula v hv]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    wedge (F.u (F.prev j)) (F.u j) / (F.slack (F.prev j) v * F.slack j v) / 2)
    (fun j _ => ?_) (Finset.mem_univ i))
  · exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((le_div_iff₀ (mul_pos (hp _) (hp _))).mpr hh.le)
  · exact (div_pos (div_pos (F.pos j) (mul_pos (hp _) (hp _))) (by norm_num)).le

end PolarVolumes.Area.Fan
