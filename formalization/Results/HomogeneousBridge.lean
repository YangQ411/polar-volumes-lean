import Results.HomogeneousLimit
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1500000

variable {V : Set Z} {f k : Z → ℝ} {g l : Idx → Z → ℝ} {u v : ℕ → Z → ℝ}

structure ApproxJet (V : Set Z) (u : ℕ → Z → ℝ) (f : Z → ℝ) (g : Idx → Z → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (u n)
  meas : StronglyMeasurable f
  gradMeas : ∀ i, StronglyMeasurable (g i)
  mass : RepLimit V u f
  grad : ∀ i, RepLimit V (fun n z => realGrad (u n) z i) (g i)

theorem ApproxJet.sub (hu : ApproxJet V u f g) (hv : ApproxJet V v k l) :
    ApproxJet V (fun n z => u n z - v n z) (fun z => f z - k z)
      (fun i z => g i z - l i z) := by
  refine ⟨fun n => (hu.smooth n).sub (hv.smooth n),hu.meas.sub hv.meas,
    fun i => (hu.gradMeas i).sub (hv.gradMeas i),hu.mass.sub hv.mass,?_⟩
  intro i
  have he (n : ℕ) (z : Z) : realGrad (fun x => u n x - v n x) z i =
      realGrad (u n) z i - realGrad (v n) z i := by
    change fderiv ℝ (u n - v n) z (axis i) = _
    rw [fderiv_sub ((hu.smooth n).differentiable (by simp) z)
      ((hv.smooth n).differentiable (by simp) z)]
    rfl
  simp_rw [he]
  exact (hu.grad i).sub (hv.grad i)

theorem strong_approx {C : Z → Block} {x G : Scalar V} (hu : StrongLift V C x G u) :
    ∃ d : Idx → Scalar V, WeakFirst x d ∧ WeakDiv C d G ∧
      ApproxJet V u (⇑x) (fun i => ⇑(d i)) := by
  obtain ⟨d,m,r,p,hx,hg,hs,hm,ht,_,_,hp,hp'⟩ := hu
  exact ⟨d,hx,hg,hs,Lp.stronglyMeasurable x,fun i => Lp.stronglyMeasurable (d i),
    ⟨m,x,hm,EventuallyEq.rfl,ht⟩,fun i => ⟨p i,d i,hp i,EventuallyEq.rfl,hp' i⟩⟩

lemma decompose (h : Z) : h = ∑ j : Idx, realVec h j • axis j := by
  ext i
  fin_cases i <;>
    simp [Fintype.sum_prod_type,Fin.sum_univ_two,realVec,axis,Pi.single_apply]

def movedGrad (χ : Z → ℝ) (h : Z) (g : Idx → Z → ℝ) (i : Idx) (z : Z) :=
  g i (move χ h z) + realGrad χ z i * ∑ j, realVec h j * g j (move χ h z)

lemma movedGrad_smooth (χ : Z → ℝ) (h : Z) (v : Z → ℝ) (i : Idx) (z : Z) :
    movedGrad χ h (fun j y => realGrad v y j) i z =
    fderiv ℝ v (move χ h z) (jac χ h z (axis i)) := by
  have e : fderiv ℝ v (move χ h z) h = ∑ j, realVec h j * realGrad v (move χ h z) j := by
    refine (congrArg (fderiv ℝ v (move χ h z)) (decompose h)).trans ?_
    rw [map_sum]
    simp [realGrad]
  simp only [movedGrad,jac,add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,map_add,map_smul,smul_eq_mul,e,realGrad]

theorem approx_core (hu : ∀ n, Test V (u n)) (hm : RepLimit V u f)
    (hd : ∀ i, RepLimit V (fun n z => realGrad (u n) z i) (g i)) :
    ∃ x : zeroSpace V, (⇑(x.val none) =ᵐ[volume.restrict V] f) ∧
      ∀ i, ⇑(x.val (some i)) =ᵐ[volume.restrict V] g i := by
  let a : Option Idx → ℕ → Z → ℝ
    | none => u
    | some i => fun n z => realGrad (u n) z i
  let b : Option Idx → Z → ℝ
    | none => f
    | some i => g i
  have h (i : Option Idx) : RepLimit V (a i) (b i) := by
    cases i with
    | none => exact hm
    | some i => exact hd i
  unfold RepLimit at h
  choose m x he hx ht using h
  let y : Ambient V := WithLp.toLp 2 x
  let w : ℕ → Ambient V := fun n => WithLp.toLp 2 (fun i => m i n)
  have hw (n : ℕ) : w n ∈ Core V := ⟨u n,hu n,he none n,fun i => he (some i) n⟩
  have hlim : Tendsto w atTop (𝓝 y) := by
    have he' : Tendsto (fun n i => m i n) atTop (𝓝 x) := tendsto_pi_nhds.mpr ht
    exact (PiLp.continuous_toLp 2 (fun _ : Option Idx => Scalar V)).continuousAt.tendsto.comp he'
  have hy : y ∈ zeroSpace V := mem_closure_iff_seq_limit.mpr ⟨w,hw,hlim⟩
  exact ⟨⟨y,hy⟩,hx none,fun i => hx (some i)⟩

theorem translated_limit_core (ho : IsOpen V) {χ : Z → ℝ} (ht : Test V χ) :
    ∀ᶠ h in 𝓝 (0:Z), ∀ {u f g}, ApproxJet V u f g →
      ∃ x : zeroSpace V,
        (⇑(x.val none) =ᵐ[volume.restrict V] fun z => f (move χ h z) - f z) ∧
        ∀ i, ⇑(x.val (some i)) =ᵐ[volume.restrict V] fun z => movedGrad χ h g i z - g i z := by
  filter_upwards [move_L2 ho ht] with h hb
  intro u f g hu
  have h1 := hu.mass.pull (T:=move χ h) hb
    (fun n => (hu.smooth n).continuous.stronglyMeasurable) hu.meas
  have h2 (i : Idx) := (hu.grad i).pull (T:=move χ h) hb
    (fun n => (((hu.smooth n).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiff_const (c:=axis i))).continuous.stronglyMeasurable) (hu.gradMeas i)
  apply approx_core (u:=fun n z => u n (move χ h z) - u n z)
    (fun n => test_difference ht h (hu.smooth n)) (h1.sub hu.mass)
  intro i
  have hd (n : ℕ) (z : Z) :
      realGrad (fun x => u n (move χ h x) - u n x) z i =
      movedGrad χ h (fun j y => realGrad (u n) y j) i z - realGrad (u n) z i := by
    rw [movedGrad_smooth]
    have hd := (hu.smooth n).differentiable (by simp)
    have he := (((hd (move χ h z)).hasFDerivAt.comp z (move_deriv ht h z)).sub
      (hd z).hasFDerivAt).fderiv
    change fderiv ℝ (u n ∘ move χ h - u n) z (axis i) = _
    rw [he]
    rfl
  simp_rw [hd]
  have hsum := RepLimit.sum (fun j => (h2 j).times ho
      (continuous_const (y:=realVec h j)) (M:=|realVec h j|) (fun _ => le_rfl)) Finset.univ
  obtain ⟨M,hM⟩ := (ht.partial i).compact.exists_bound_of_continuous
    (ht.partial i).smooth.continuous
  exact ((h2 i).add (hsum.times ho (ht.partial i).smooth.continuous hM)).sub (hu.grad i)

theorem translated_strong_minus_approx (ho : IsOpen V) {χ : Z → ℝ} (ht : Test V χ)
    {C : Z → Block} {x G : Scalar V} (hu : StrongLift V C x G u) (hv : ApproxJet V v k l) :
    ∃ d : Idx → Scalar V, WeakFirst x d ∧ WeakDiv C d G ∧
      ∀ᶠ h in 𝓝 (0:Z), ∃ y : zeroSpace V,
        (⇑(y.val none) =ᵐ[volume.restrict V] fun z =>
          (x (move χ h z) - k (move χ h z)) - (x z - k z)) ∧
        ∀ i, ⇑(y.val (some i)) =ᵐ[volume.restrict V] fun z =>
          movedGrad χ h (fun j z => d j z - l j z) i z - (d i z - l i z) := by
  obtain ⟨d,hx,hg,ha⟩ := strong_approx hu
  refine ⟨d,hx,hg,?_⟩
  filter_upwards [translated_limit_core ho ht] with h hh
  exact hh (ha.sub hv)

#print axioms translated_strong_minus_approx
#print axioms ApproxJet.sub
#print axioms strong_approx
#print axioms translated_limit_core
end PolarVolumes.LocalLift.Sobolev.Dirichlet
