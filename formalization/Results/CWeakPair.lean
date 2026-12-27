import Results.CWeakMap
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 180000

variable {V D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E}

theorem adjusted_at (hc : SmoothCoeff D a) {x : E} (hs : fourEquiv.symm (chart x₀ S x) ∈ D) :
    smooth (adjusted (transfer a) x₀ S) x := by
  have hh : ContDiff ℝ ∞ (chart x₀ S) := contDiff_const.add (lin S).contDiff
  have ha : smooth (transfer a) (chart x₀ S x) := by
    simpa using transfer_smooth hc hs
  intro i j
  simp only [adjusted,Matrix.sub_apply,Matrix.mul_apply]
  refine ContDiffAt.sub (ContDiffAt.sum fun k _ => ContDiffAt.mul
    (ContDiffAt.sum fun l _ => contDiffAt_const.mul ?_) contDiffAt_const) contDiffAt_const
  exact (ha l k).comp x hh.contDiffAt

theorem scaled_smooth (hc : SmoothCoeff D a) (hi : MapsTo (F x₀ S ρ) V D) :
    SmoothCoeff V (scaled a x₀ S ρ) := by
  intro z hz i j
  have ht : ContDiff ℝ ∞ (fun y : Z => ρ • fourEquiv y) :=
    (contDiff_const (c:=ρ)).smul fourEquiv.contDiff
  have hb := adjusted_at (x₀:=x₀) (S:=S) (x:=ρ • fourEquiv z) hc (hi hz)
  simp only [scaled,Matrix.submatrix_apply,Matrix.add_apply]
  have hm := (hb (index.symm i) (index.symm j)).comp (f:=fun y : Z => ρ • fourEquiv y)
    z ht.contDiffAt
  exact contDiffAt_const.add hm

lemma reindex_dot (p q : Idx → ℝ) (b : Block) :
    p ⬝ᵥ (b *ᵥ q) = (p ∘ index) ⬝ᵥ ((b.submatrix index index) *ᵥ (q ∘ index)) := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp index]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp index (fun j => b (index i) j * q j)]
  rfl

lemma change_index (S : M) (ρ : ℝ) (p : Idx → ℝ) :
    (changeGrad S ρ p ∘ index) = pull S ρ (p ∘ index) := by
  funext i
  simp only [Function.comp_apply,changeGrad,pull,Pi.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  rw [← Equiv.sum_comp index,Finset.mul_sum]
  simp [mul_assoc]

lemma scaled_pair (hs : S.PosDef) (x₀ : E) (ρ : ℝ) (a : Z → Block) (z : Z)
    (p q : Idx → ℝ) :
    changeGrad S ρ p ⬝ᵥ (scaled a x₀ S ρ z *ᵥ changeGrad S ρ q) =
      ρ^2 * (p ⬝ᵥ (a (F x₀ S ρ z) *ᵥ q)) := by
  have he : (scaled a x₀ S ρ z).submatrix index index =
      S⁻¹ * ((a (F x₀ S ρ z)).submatrix index index) * S⁻¹ := by
    ext i j
    simp only [scaled,Matrix.submatrix_apply,index.symm_apply_apply,adjusted,add_sub_cancel]
    rfl
  rw [reindex_dot,reindex_dot p,change_index,change_index,he,pair hs]

#print axioms scaled_smooth
#print axioms scaled_pair
end PolarVolumes.Schauder.Newton.Affine