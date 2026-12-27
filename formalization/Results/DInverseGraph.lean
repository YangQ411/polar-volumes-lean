import Results.WeakInverse
import Results.OperatorGraphPolynomial
import Results.GraphInverse
noncomputable section
namespace PolarVolumes.LocalLift.Inverse
open PolarVolumes.Linearization
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 14000
set_option synthInstance.maxHeartbeats 260000
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K G : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def Equation (j : E →L[ℝ] H) (e : E) (r : ℝ) (x : E) (g : H) (d : ℝ) : Prop :=
  ∀ y, -energy j x y + r * ⟪j x,j y⟫ - d * ⟪j e,j y⟫ = ⟪g,j y⟫

/-- Equality of masses determines the whole graph for two weak inputs,
even with different right hand sides and different corrections. -/
theorem graph_identity {j : E →L[ℝ] H} {e x u : E} {r d c : ℝ} {g h : H}
    (hx : Equation j e r x g d) (hu : Equation j e r u h c)
    (he : j x = j u) : x = u := by
  have hz : j (x-u) = 0 := by rw [map_sub,he,sub_self]
  have a := hx (x-u)
  have b := hu (x-u)
  simp only [energy,hz,inner_zero_right,mul_zero,sub_zero,add_zero,neg_eq_zero] at a b
  have hh : ⟪x-u,x-u⟫ = 0 := by rw [inner_sub_left,a,b,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

theorem force_identity {j : E →L[ℝ] H} (hj : DenseRange j)
    {e x : E} {r d : ℝ} {g h : H}
    (hx : Equation j e r x g d) (hu : Equation j e r x h d) : g = h := by
  have he (v : H) : ⟪g,v⟫ = ⟪h,v⟫ := by
    refine hj.induction_on (p:=fun y => ⟪g,y⟫ = ⟪h,y⟫) v ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    · exact fun y => (hx y).symm.trans (hu y)
  apply sub_eq_zero.mp
  refine inner_self_eq_zero.mp (show ⟪g-h,g-h⟫ = 0 from ?_)
  rw [inner_sub_left,he,sub_self]

open Area Linearization.Model PolyCore
theorem dense_mass {Q : Set Plane} (hk : IsCompact Q)
    (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] ℂ) (hw : Continuous W) :
    DenseRange (J hk W hw) := by
  apply (massMap_dense hk).mono
  rintro _ ⟨u,rfl⟩
  exact ⟨test (A hk) (derivL W hk hw) (incl u),rfl⟩

#print axioms graph_identity
#print axioms force_identity
#print axioms dense_mass
end PolarVolumes.LocalLift.Inverse
