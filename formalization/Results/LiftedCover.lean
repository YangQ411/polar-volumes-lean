import Results.LiftedJet
noncomputable section
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 4000000

namespace PolarVolumes.Lifted
open Set Filter
open scoped Topology

variable {E Q ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Cover (ι E Q : Type) [NormedAddCommGroup E] where
  U : ι → Set E
  op : ∀ i, IsOpen (U i)
  base : ∀ i, E
  inside : ∀ i, base i ∈ U i
  proj : ι → E → Q

namespace Cover
variable (A : Cover ι E Q)

structure Site where
  i : ι
  x : E
  hx : x ∈ A.U i

instance : TopologicalSpace A.Site := ⊥
instance : DiscreteTopology A.Site := ⟨rfl⟩

def coord (i : ι) (x : E) : A.Site := by
  classical
  exact if h : x ∈ A.U i then ⟨i,x,h⟩ else ⟨i,A.base i,A.inside i⟩

theorem coord_in (i : ι) (x : E) (hx : x ∈ A.U i) :
    A.coord i x = ⟨i,x,hx⟩ := by simp [coord,hx]

def point (x : A.Site) := A.proj x.i x.x
def weight (α : ℝ) (x y : A.Site) : ℝ := by
  classical
  exact if x.i = y.i then (dist x.x y.x ^ α)⁻¹ else 0

abbrev ZeroSpace (α : ℝ) := ↥(compatible (A.weight α) A.point)
abbrev TwoSpace (α : ℝ) := ↥(jets (A.weight α) A.point A.U A.coord)

instance twoComplete (α : ℝ) : CompleteSpace (A.TwoSpace α) :=
  jets_complete _ _ _ _ A.op

theorem spaces_complete (α : ℝ) :
    CompleteSpace (A.ZeroSpace α) ∧ CompleteSpace (A.TwoSpace α) :=
  ⟨inferInstance, inferInstance⟩

theorem holder {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (u : Field (A.weight α) F) (x y : A.Site) (h : x.i = y.i) :
    ‖u.val.1 x - u.val.1 y‖ ≤ ‖u‖ * dist x.x y.x ^ α := by
  by_cases eq : x.x = y.x
  · have he : x = y := by
      cases x; cases y; simp_all
    subst y
    simp only [sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (dist_nonneg) _)
  have hp := Real.rpow_pos_of_pos (dist_pos.mpr eq) α
  have hh := diff_bound u x y
  rw [weight,if_pos h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_eq_div] at hh
  exact (div_le_iff₀ hp).mp hh

def inclusion (α : ℝ) : A.TwoSpace α →L[ℝ] A.ZeroSpace α :=
  (ContinuousLinearMap.fst ℝ _ _).comp (jets (A.weight α) A.point A.U A.coord).subtypeL

#print axioms inclusion
#print axioms spaces_complete
#print axioms holder
end Cover
end PolarVolumes.Lifted
