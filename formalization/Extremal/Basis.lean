import Geo.GlobalModel
import Geo.Coordinates
import RoundTwo.FCVolume
noncomputable section
open Set MeasureTheory PolarVolumes.Area RoundTwo P3A P2B Geo Module Matrix
open scoped ENNReal Real Matrix
namespace Extremal
set_option maxHeartbeats 1700000
set_option maxRecDepth 2400
variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}

theorem span_labels (g : Polyhedral m b W) :
    Submodule.span ℝ (ivec '' (W : Set (Z 3))) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  refine eq_bot_iff.mpr ?_
  intro φ hφ
  have hv := (Submodule.mem_dualAnnihilator φ).mp hφ
  let ψ : P6.Dual := φ.toContinuousLinearMap
  have z (u) (hu : u ∈ W) : ψ (ivec u) = 0 :=
    hv _ (Submodule.subset_span ⟨u,hu,rfl⟩)
  have hh : ψ = 0 := g.pointed ψ (by rw [g.cone];exact fun u hu => (z u hu).ge)
    (by rw [g.cone];exact fun u hu => by simp [z u hu])
  change φ = 0
  exact LinearMap.ext fun x => DFunLike.congr_fun hh x

theorem three (g : Polyhedral m b W) :
    3 ≤ W.card ∧ ∃ u : Fin 3 → Z 3, (∀ i, u i ∈ W) ∧ LinearIndependent ℝ (ivec ∘ u) := by
  classical
  obtain ⟨s,hs,sp,li⟩ := exists_linearIndependent ℝ (ivec '' (W : Set (Z 3)))
  rw [span_labels g] at sp
  let :=  ((W.finite_toSet.image ivec).subset hs).fintype
  let B : Basis s ℝ (E 3) := Basis.mk li (by rw [Subtype.range_coe];exact sp.ge)
  have size : Fintype.card s = 3 := by
    rw [← finrank_eq_card_basis B];simp [E]
  let e : Fin 3 ≃ s := Fintype.equivOfCardEq (by simp [size])
  choose u hu eq using fun i => hs (e i).property
  have eq' : ivec ∘ u = Subtype.val ∘ e := funext eq
  have li' : LinearIndependent ℝ (ivec ∘ u) := eq'.symm ▸ (li.comp e e.injective)
  have inj : Function.Injective (fun i => (⟨u i,hu i⟩ : ↥W)) := by
    intro i j h
    exact li'.injective (congrArg ivec (congrArg Subtype.val h))
  exact ⟨by simpa using Fintype.card_le_of_injective _ inj,u,hu,li'⟩

def rows (u : Fin 3 → Z 3) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => ![(u 0 j:ℚ) - u 2 j,(u 1 j:ℚ) - u 2 j,(u 2 j:ℚ)] i

abbrev Mat := Matrix (Fin 3) (Fin 3)
def liftQ (a : Mat ℚ) : Mat ℝ := (algebraMap ℚ ℝ).mapMatrix a

theorem unit_rows (u : Fin 3 → Z 3) (li : LinearIndependent ℝ (ivec ∘ u)) :
    (liftQ (rows u)).det ≠ 0 := by
  let U : Mat ℝ := Matrix.of (ivec ∘ u)
  have h : IsUnit U := Matrix.linearIndependent_row_iff_isUnit.mp li
  have hh := (Matrix.isUnit_iff_isUnit_det U).mp h
  have eq : (liftQ (rows u)).det = U.det := by
    simp [liftQ,rows,Matrix.det_fin_three,U,ivec]
    ring
  exact eq.symm ▸ hh.ne_zero

end Extremal
