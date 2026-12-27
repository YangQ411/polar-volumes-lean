import Results.LevelMetric

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)

variable (e : Coord ≃L[ℝ] Domain)
def levelGram (x : Domain) : Matrix Index Index ℝ :=
  Matrix.of fun i j => levelMetric c cov hp P a e x (frame i) (frame j)

theorem levelGram_pos (x : Domain) : (levelGram c cov hp P a e x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change star (levelMetric c cov hp P a e x (frame j) (frame i)) =
      levelMetric c cov hp P a e x (frame i) (frame j)
    rw [star_trivial,metric_symmetric]
  intro u hu
  have hn : frame.equivFun.symm u ≠ 0 := fun h =>
    hu (frame.equivFun.symm.injective (h.trans (map_zero _).symm))
  have hw := metric_pos c cov hp P a e x _ hn
  rw [Module.Basis.equivFun_symm_apply] at hw
  simp only [levelGram,Matrix.of_apply,levelMetric,dotProduct,Matrix.mulVec,
    Pi.star_apply,star_trivial,map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum] at hw ⊢
  rw [Finset.sum_comm] at hw
  convert hw using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem levelWeight_eq (x : Domain) :
    levelWeight c cov hp P a e x = Real.sqrt (levelGram c cov hp P a e x).det := by
  unfold levelWeight weight
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  rfl

theorem arbitrary_density_pos {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (h : M.PosDef) : 0 < Real.sqrt M.det := by
  have h₁ := h.det_pos
  exact Real.sqrt_pos.mpr h₁

theorem levelWeight_pos (x : Domain) : 0 < levelWeight c cov hp P a e x := by
  rw [levelWeight_eq]
  exact arbitrary_density_pos (levelGram_pos c cov hp P a e x)

theorem smooth_det {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → Matrix ι ι ℝ)
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) :
    ContDiff ℝ ∞ (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  exact fun i _ => h (σ i) i

theorem levelWeight_smooth : ContDiff ℝ ∞ (levelWeight c cov hp P a e) := by
  rw [funext (levelWeight_eq c cov hp P a e)]
  have hd := smooth_det (levelGram c cov hp P a e)
    (fun i j => metric_smooth c cov hp P a e (frame i) (frame j))
  exact hd.sqrt (fun x => (levelGram_pos c cov hp P a e x).det_pos.ne')

variable (b : U) (g : Coord ≃L[ℝ] Domain)

theorem levelWeight_overlap {x : Domain} (h : x ∈ valid c cov hp P Q a e b) :
    let A := switch c cov hp P Q a e b g
    levelWeight c cov hp P a e x =
      |(fderiv ℝ A x).det| * levelWeight c cov hp Q b g (A x) := by
  intro A
  let L := liftChart c cov hp Q b g
  let G := normalizedMetric (c.choose ∘ Q.write) (L (A x))
  have he : levelGram c cov hp P a e x =
      tensor G ((fderiv ℝ L (A x)).comp (fderiv ℝ A x)) := by
    ext i j
    exact metric_overlap c cov hp P Q a e b g h (frame i) (frame j)
  change Real.sqrt (levelGram c cov hp P a e x).det =
    |(fderiv ℝ A x).det| * Real.sqrt (tensor G (fderiv ℝ L (A x))).det
  rw [he,pullback,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix]
  rw [show ∀ a b : ℝ, a*b*a = a^2*b by intros; ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

#print axioms levelWeight_pos
#print axioms levelWeight_smooth
#print axioms levelWeight_overlap
end PolarVolumes.Analytic.LinkIntegral
