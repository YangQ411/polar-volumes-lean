import Results.CMoveDet
import Results.HomogeneousBridge
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}

variable {C : Z → Block} {s : ℝ}

def rv (i : Idx) : Z →L[ℝ] ℝ :=
  if i.2 = 0 then Complex.reCLM.comp (ContinuousLinearMap.proj (R:=ℝ) i.1)
  else Complex.imCLM.comp (ContinuousLinearMap.proj (R:=ℝ) i.1)

lemma rv_eq (i : Idx) (x : Z) : rv i x = realVec x i := by
  by_cases hi : i.2 = 0 <;> simp [rv,realVec,hi]

def lin (v : Idx → ℝ) : Z →L[ℝ] ℝ := ∑ j : Idx, v j • rv j

lemma lin_ax (v : Idx → ℝ) (j : Idx) : lin v (axis j) = v j := by
  simp [lin,sum_apply,rv_eq,axis_single,Pi.single_apply]

lemma lin_eval (v : Idx → ℝ) (x : Z) : lin v x = ∑ j, realVec x j * v j := by
  simp [lin,sum_apply,rv_eq,mul_comm]

lemma recover_deriv (D : Z →L[ℝ] Z) (hD : D.IsInvertible) (a : Z →L[ℝ] ℝ) :
    (rows D.inverse)ᵀ *ᵥ (fun j => a (D (axis j))) = (fun i => a (axis i)) := by
  funext i
  change (∑ j, realVec (D.inverse (axis i)) j * a (D (axis j))) = _
  have h := congrArg (fun z => a (D z)) (decompose (D.inverse (axis i)))
  simp only [hD.self_apply_inverse,map_sum,map_smul,smul_eq_mul] at h
  exact h.symm

lemma moved_recover (h z : Z) (he : (jac χ h z).IsInvertible) (g : Idx → Z → ℝ) :
    (rows (jac χ h z).inverse)ᵀ *ᵥ (fun j => movedGrad χ h g j z) =
      (fun i => g i (move χ h z)) := by
  have hr := recover_deriv _ he (lin (fun i => g i (move χ h z)))
  simp only [jac,add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    map_add,map_smul,smul_eq_mul,lin_ax] at hr
  simp only [lin_eval] at hr
  exact hr

lemma transported_pair (h z : Z) (a b : Idx → ℝ) :
    a ⬝ᵥ transport C χ h z *ᵥ b =
    (jac χ h z).det * (((rows (jac χ h z).inverse)ᵀ *ᵥ a) ⬝ᵥ
        C (move χ h z) *ᵥ ((rows (jac χ h z).inverse)ᵀ *ᵥ b)) := by
  unfold transport
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose,Matrix.mulVec_transpose]

lemma perturbed_energy (h : Z)
    (hr : ∀ i j z, actual C s χ h i j z = raw C s χ i j (h,z))
    (u v : Ambient V) (z : Z) :
    energy C s u v z + perturb (actual C s χ h) u v z =
    gradSlot v z ⬝ᵥ transport C χ h z *ᵥ gradSlot u z -
      s * (jac χ h z).det * (v none z * u none z) := by
  have hp : perturb (actual C s χ h) u v z =
      (v none z * (-s * ((jac χ h z).det - 1))) * u none z +
      gradSlot v z ⬝ᵥ (transport C χ h z - C z) *ᵥ gradSlot u z := by
    simp only [perturb,Fintype.sum_option,hr,raw,mul_zero,zero_mul,
      Finset.sum_const_zero,zero_add,add_zero,gradSlot,dotProduct,Matrix.mulVec,Finset.mul_sum,
      Matrix.sub_apply,mul_assoc]
  rw [energy,hp,Matrix.sub_mulVec,dotProduct_sub]
  ring

#print axioms moved_recover
#print axioms transported_pair
#print axioms perturbed_energy
def WeakEnergy (C : Z → Block) (s : ℝ) (u : Ambient V) : Prop :=
  ∀ y : zeroSpace V, value C s u y.val = 0

lemma weak_test (ho : IsOpen V) {M : ℝ} (hc : SmoothCoeff V C)
    (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M) {u : Ambient V} (hw : WeakEnergy C s u)
    {ψ : Z → ℝ} (hp : Test V ψ) :
    (∫ z in V, realGrad ψ z ⬝ᵥ C z *ᵥ gradSlot u z - s * (ψ z * u none z)) = 0 := by
  let v : Ambient V := WithLp.toLp 2 (fun
    | none => hp.memLp.toLp _
    | some i => (hp.partial i).memLp.toLp _)
  have hm : v ∈ Core V :=
    ⟨ψ,hp,hp.memLp.coeFn_toLp,fun i => (hp.partial i).memLp.coeFn_toLp⟩
  have he := hw ⟨v,subset_closure hm⟩
  change value C s u v = 0 at he
  rw [(int_energy ho hc hM s u v).2] at he
  refine (integral_congr_ae ?_).trans he
  have hd : ∀ᵐ z ∂volume.restrict V, ∀ i, v (some i) z = realGrad ψ z i :=
    ae_all_iff.mpr fun i => (hp.partial i).memLp.coeFn_toLp
  filter_upwards [hd,hp.memLp.coeFn_toLp] with z hz ha
  have hx : gradSlot v z = realGrad ψ z := funext hz
  change v none z = ψ z at ha
  simp only [energy,ha,hx]

lemma test_inverse {T : Z ≃ₜ Z} (hd : ContDiff ℝ ∞ (T.symm : Z → Z))
    (hp : T '' V = V) {θ : Z → ℝ} (ht : Test V θ) : Test V (θ ∘ T.symm) :=
  test_pullback hd (by rw [← T.image_eq_preimage_symm]; exact hp) ht

lemma test_recover {T : Z ≃ₜ Z} (h : Z) (hT : (T : Z → Z) = move χ h)
    (hd : ContDiff ℝ ∞ (T.symm : Z → Z)) (ht : Test V χ)
    {θ : Z → ℝ} (hθ : Test V θ) (z : Z) (he : (jac χ h z).IsInvertible) :
    (rows (jac χ h z).inverse)ᵀ *ᵥ realGrad θ z =
      realGrad (θ ∘ T.symm) (move χ h z) := by
  let ψ := θ ∘ T.symm
  have hψ : ContDiff ℝ ∞ ψ := hθ.smooth.comp hd
  have h1 : ψ ∘ move χ h = θ := by
    rw [← hT]
    funext y
    simp [ψ]
  have e := (((hψ.differentiable (by simp)) (move χ h z)).hasFDerivAt.comp z
    (move_deriv ht h z)).fderiv
  rw [h1] at e
  unfold realGrad
  rw [e]
  exact recover_deriv _ he (fderiv ℝ ψ (move χ h z))

variable {M a : ℝ}


/-- Five actual components of the translated first jet, with the derivative
of the localized change of variables included. -/
def Pulled (χ : Z → ℝ) (h : Z) (u w : Ambient V) : Prop :=
  (∀ᵐ z ∂volume.restrict V, w none z = u none (move χ h z)) ∧
    ∀ᵐ z ∂volume.restrict V, gradSlot w z =
      fun j => movedGrad χ h (fun i => ⇑(u (some i))) j z

theorem transformed_tests (ho : IsOpen V) (hc : SmoothCoeff V C)
    (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M) (ht : Test V χ) (s : ℝ) :
    ∀ᶠ h in 𝓝 (0:Z), ∀ u w : Ambient V, WeakEnergy C s u → Pulled χ h u w →
      ∀ y : zeroSpace V, y.val ∈ Core V →
        value C s w y.val + delta (actual C s χ h) w y.val = 0 := by
  filter_upwards [localized_translation ht,move_change_variables ho ht,
    (actual_family ht hc s).2.2] with h hT hcv hr
  obtain ⟨T,hT,_,hd,he,_,_,hp⟩ := hT
  intro u w hu hw y hy
  obtain ⟨θ,hθ,hm,hg⟩ := hy
  have hp' := test_inverse hd hp hθ
  have hf := weak_test ho hc hM hu hp'
  rw [hcv] at hf
  obtain ⟨hi,hi'⟩ := int_energy ho hc hM s w y.val
  obtain ⟨hj,hj'⟩ := int_delta ho (actual C s χ h) w y.val
  rw [hi',hj',← integral_add hi hj]
  refine (integral_congr_ae ?_).trans hf
  have ha : ∀ᵐ z ∂volume.restrict V, gradSlot y.val z = realGrad θ z := by
    filter_upwards [ae_all_iff.mpr (fun i => hg i)] with z hz
    exact funext hz
  filter_upwards [hw.1,hw.2,hm,ha] with z hz hz' heq hy
  have ht' : (θ ∘ T.symm) (move χ h z) = θ z := by rw [← hT]; simp
  rw [perturbed_energy h hr,hy,hz',heq,hz,transported_pair,
    test_recover h hT hd ht hθ z (he z),moved_recover h z (he z),ht']
  unfold gradSlot
  ring

theorem transformed (ho : IsOpen V) (hc : SmoothCoeff V C)
    (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M) (ht : Test V χ) (s : ℝ) :
    ∀ᶠ h in 𝓝 (0:Z), ∀ u w : Ambient V, WeakEnergy C s u → Pulled χ h u w →
      ∀ y : zeroSpace V, value C s w y.val + delta (actual C s χ h) w y.val = 0 := by
  obtain ⟨b,hb⟩ := bounded_form ho C s hc hM
  obtain ⟨L,hL⟩ := multiply_clm ho
  filter_upwards [transformed_tests ho hc hM ht s] with h hh
  intro u w hu hw y
  let F := b + correction L (actual C s χ h)
  have he (v : zeroSpace V) : F w v = value C s w v.val + delta (actual C s χ h) w v.val := by
    change b w v + correction L _ w v = _
    rw [hb,correction_val hL]
  have hz : F w = 0 := by
    apply on_core (b:=F) (u:=w)
    intro v hv
    exact (he v).trans (hh u w hu hw v hv)
  rw [← he,hz]
  rfl

#print axioms transformed

end PolarVolumes.LocalLift.Sobolev.Dirichlet
