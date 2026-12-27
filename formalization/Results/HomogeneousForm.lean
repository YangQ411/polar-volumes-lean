import Results.HomogeneousVariation
import Results.HomogeneousPoint
import Results.SobolevDiv
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000
variable {V : Set Z}

abbrev Block := Matrix Idx Idx ℝ
abbrev Form (V : Set Z) := Ambient V →L[ℝ] zeroSpace V →L[ℝ] ℝ

theorem multiplier (ho : IsOpen V) (c : Z → ℝ) (hc : ContinuousOn c V)
    {M : ℝ} (hM : ∀ z ∈ V, |c z| ≤ M) :
    ∃ T : Scalar V →L[ℝ] Scalar V, ∀ u : Scalar V,
      ⇑(T u) =ᵐ[volume.restrict V] fun z => c z * u z := by
  have hi (u : Scalar V) : MemLp (fun z => c z * u z) 2 (volume.restrict V) := by
    refine (Lp.memLp u).of_le_mul (c:=M)
      ((hc.aestronglyMeasurable ho.measurableSet).mul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
  let T : Scalar V →ₗ[ℝ] Scalar V :=
    { toFun := fun u => (hi u).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        refine (hi (u+v)).coeFn_toLp.trans (EventuallyEq.trans ?_
          (Lp.coeFn_add ((hi u).toLp _) ((hi v).toLp _)).symm)
        filter_upwards [(hi u).coeFn_toLp,(hi v).coeFn_toLp,Lp.coeFn_add u v] with z hu hv hz
        simp only [Pi.add_apply,hu,hv,hz,mul_add]
      map_smul' := by
        intro a u
        apply Lp.ext
        refine (hi (a • u)).coeFn_toLp.trans (EventuallyEq.trans ?_
          (Lp.coeFn_smul a ((hi u).toLp _)).symm)
        filter_upwards [(hi u).coeFn_toLp,Lp.coeFn_smul a u] with z hu hz
        simp only [Pi.smul_apply,hu,hz,smul_eq_mul]
        ring }
  have hb (u : Scalar V) : ‖T u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ae_restrict_mem ho.measurableSet,(hi u).coeFn_toLp] with z hz hu
    change ‖(hi u).toLp _ z‖ ≤ _
    rw [hu,norm_mul]
    exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
  exact ⟨T.mkContinuous M hb,fun u => (hi u).coeFn_toLp⟩

def piece (i j : Option Idx) (T : Scalar V →L[ℝ] Scalar V) : Form V :=
  ((ContinuousLinearMap.compL ℝ (zeroSpace V) (Scalar V) ℝ).flip
    ((component i).comp (zeroSpace V).subtypeL)).comp
      ((innerSL ℝ).comp (T.comp (component j)))

lemma piece_val (i j : Option Idx) (T : Scalar V →L[ℝ] Scalar V) (u : Ambient V) (v : zeroSpace V) :
    piece i j T u v = ⟪T (u j),v.val i⟫ := rfl

def value (C : Z → Block) (s : ℝ) (u v : Ambient V) : ℝ :=
  (∑ i : Idx, ∑ j : Idx, ∫ z in V, (v (some i) z * C z i j) * u (some j) z) -
    s * ⟪u none,v none⟫

theorem bounded_form (ho : IsOpen V) (C : Z → Block) (s : ℝ) (hc : SmoothCoeff V C)
    {M : ℝ} (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M) :
    ∃ b : Form V, ∀ u v, b u v = value C s u v.val := by
  choose T hT using fun i j => multiplier ho (fun z => C z i j)
    (fun z hz => (hc z hz i j).continuousAt.continuousWithinAt) (M:=M)
    (fun z hz => hM z hz i j)
  refine ⟨(∑ i : Idx, ∑ j : Idx, piece (some i) (some j) (T i j)) -
    s • piece none none (ContinuousLinearMap.id ℝ _),?_⟩
  intro u v
  simp only [sub_apply,smul_apply,smul_eq_mul,sum_apply,
    piece_val,ContinuousLinearMap.id_apply,value]
  apply congrArg (· - s * ⟪u none,v.val none⟫)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hT i j (u (some j))] with z hz
  rw [hz,Real.inner_apply]
  ring

#print axioms multiplier
#print axioms bounded_form

end PolarVolumes.LocalLift.Sobolev.Dirichlet
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000
variable {V : Set Z}

variable {C : Z → Block} {M a s : ℝ}

theorem lower (ho : IsOpen V) (hc : SmoothCoeff V C)
    (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (g : Idx → Scalar V) :
    a * (∑ i, ‖g i‖^2) ≤
      ∑ i, ∑ j, ∫ z in V, (g i z * C z i j) * g j z := by
  have hi (i j : Idx) :
      Integrable (fun z => (g i z * C z i j) * g j z) (volume.restrict V) := by
    obtain ⟨T,hT⟩ := multiplier ho (fun z => C z i j)
      (fun z hz => (hc z hz i j).continuousAt.continuousWithinAt)
      (M:=M) (fun z hz => hM z hz i j)
    apply (L2.integrable_inner (𝕜:=ℝ) (T (g j)) (g i)).congr
    filter_upwards [hT (g j)] with z hz
    rw [hz,Real.inner_apply]
    ring
  have hj (i : Idx) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  have ht := integral_mono_ae
    ((integrable_finsetSum Finset.univ (fun i _ => (Lp.memLp (g i)).integrable_sq)).const_mul a)
    (integrable_finsetSum Finset.univ (fun i _ => hj i)) (by
      filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
      simpa only [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc,pow_two]
        using hel z hz (fun i => g i z))
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (Lp.memLp (g i)).integrable_sq),
    integral_finsetSum _ (fun i _ => hj i)] at ht
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)] at ht
  simp_rw [norm_sq _ EventuallyEq.rfl]
  exact ht

theorem coercive (ho : IsOpen V) (hb : ∀ x ∈ V, |first x| ≤ 1)
    (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hs : 4*|s| < a) {b : Form V} (he : ∀ u v, b u v = value C s u v.val) :
    IsCoercive (b.comp (zeroSpace V).subtypeL) := by
  refine ⟨(a-4*|s|)/5,by linarith,?_⟩
  intro u
  have hp := poincare ho hb u
  have hl := lower ho hc hM hel (fun i => u.val (some i))
  have hf := mul_le_mul_of_nonneg_left hp (abs_nonneg s)
  have hg := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.le)
  have hz := mul_le_mul_of_nonneg_right (le_abs_self s) (sq_nonneg ‖u.val none‖)
  change _ ≤ b u.val u
  rw [he,value,real_inner_self_eq_norm_sq, mul_assoc,← pow_two,norm_split]
  linarith only [hf,hg,hz,hl]

#print axioms lower
#print axioms coercive

end PolarVolumes.LocalLift.Sobolev.Dirichlet
