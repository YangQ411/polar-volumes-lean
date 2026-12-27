import Extremal.Interior
noncomputable section
open Set MeasureTheory PolarVolumes.Area RoundTwo P3A P2B Geo Module Matrix
open scoped ENNReal Real Matrix
namespace Extremal
set_option maxHeartbeats 1700000
set_option maxRecDepth 2400
variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}

def half (u : E 3) := {y : E 3 | u ⬝ᵥ y ≤ 1/2}

theorem half_measurable (u : E 3) : MeasurableSet (half u) := by
  apply IsClosed.measurableSet
  exact isClosed_le (f := fun y : E 3 => u ⬝ᵥ y) (by unfold dotProduct;fun_prop) continuous_const

def coordSwap : E 3 ≃ᵐ FC.Moment :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2:Fin 3)).trans
    MeasurableEquiv.prodComm

theorem swap_pres : MeasurePreserving coordSwap volume volume := by
  have sw : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × Plane) ≃ᵐ FC.Moment) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact sw.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2:Fin 3))

namespace SliceFrame
variable {L : P6.Dual} (a : SliceFrame L)

theorem coord_eq (v : P6.Dual) :
    coordSwap (toLin' a.A (coords v)) = a.moment v := by
  apply Prod.ext
  · apply plane_ext <;> rfl
  · rfl

theorem cut_set (x : Plane) (hl : ∀ n ∈ W, L (ivec n) = 1) :
    (toLin' a.A) '' (half (a.dir x) ∩ (coords '' {v | positive W v})) =
    coordSwap ⁻¹' (FC.cut (a.body W) x 3 (1/2)) := by
  ext y
  constructor
  · rintro ⟨_,⟨hc,v,hv,rfl⟩,rfl⟩
    rw [mem_preimage,a.coord_eq]
    refine ⟨(a.mem_cone hl v).mpr hv,?_⟩
    change a.dir x ⬝ᵥ coords v ≤ 1/2 at hc
    rwa [dot_coords,a.eval_dir] at hc
  · intro hy
    obtain ⟨v,hv⟩ := a.onto (coordSwap y)
    rw [mem_preimage,← hv] at hy
    refine ⟨coords v,⟨?_,⟨v,(a.mem_cone hl v).mp hy.1,rfl⟩⟩,
      coordSwap.injective ((a.coord_eq v).trans hv)⟩
    change a.dir x ⬝ᵥ coords v ≤ 1/2
    rw [dot_coords,a.eval_dir]
    exact hy.2

theorem cut_measure (x : Plane) (hl : ∀ n ∈ W, L (ivec n) = 1) :
    (volume (FC.cut (a.body W) x 3 (1/2))).toReal =
      |a.A.det| * (volume (half (a.dir x) ∩ (coords '' {v | positive W v}))).toReal := by
  rw [← swap_pres.measure_preimage_equiv,← a.cut_set x hl,
    Measure.addHaar_image_linearMap,LinearMap.det_toLin',ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

end SliceFrame
end Extremal