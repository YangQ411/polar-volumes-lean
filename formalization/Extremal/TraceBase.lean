import Fwd.IntrinsicTrace
noncomputable section
namespace Extremal
open Set Filter Fwd.Warp 
open scoped ContDiff Topology
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 42000
set_option synthInstance.maxHeartbeats 550000
set_option maxRecDepth 2800
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Covariant derivative of X and of a varying endomorphism. -/
def nab (C : Conn V) (X : V → V) (p : V) : V →L[ℝ] V :=
  fderiv ℝ X p + C p (X p)

def div (C : Conn V) (X : V → V) (p : V) : ℝ :=
  LinearMap.trace ℝ V (nab C X p).toLinearMap

def cov (C : Conn V) (S : V → V →L[ℝ] V) (p w : V) : V →L[ℝ] V :=
  fderiv ℝ S p w + (C p w).comp (S p) - (S p).comp (C p w)

variable {C : Conn V} {X Y : V → V} {J : V → V →L[ℝ] V} {p : V}

theorem nab_smooth (hC : ContDiffAt ℝ ∞ C p) (hX : ContDiffAt ℝ ∞ X p) :
    ContDiffAt ℝ ∞ (nab C X) p :=
  (hX.fderiv_right (by simp)).add (hC.clm_apply hX)

theorem cov_formula (hC : ContDiffAt ℝ ∞ C p) (hX : ContDiffAt ℝ ∞ X p) 
    (hs : ∀ᶠ z in 𝓝 p, ∀ u v, C z u v = C z v u) (w v : V) :
    cov C (nab C X) p w v =
      fderiv ℝ (fderiv ℝ X) p w v + fderiv ℝ (fun z => C z v (X p)) p w
      + C p v (fderiv ℝ X p w) + C p w (nab C X p v) - nab C X p (C p w v) := by
  have dC := (hC.differentiableAt (by simp)).hasFDerivAt
  have dX := (hX.differentiableAt (by simp)).hasFDerivAt
  have dc (v : V) := hasFDerivAt_const (𝕜:=ℝ) v p
  have d1 := ((hX.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e : (fun z => nab C X z v) =ᶠ[𝓝 p] (fun z => fderiv ℝ X z v + C z v (X z)) := by
    filter_upwards [hs] with z hz
    simp only [nab,add_apply,hz (X z) v]
  have h1 := (d1.clm_apply (dc v)).add ((dC.clm_apply (dc v)).clm_apply dX)
  have h2 := ((dC.clm_apply (dc v)).clm_apply (dc (X p)))
  have h3 := (((nab_smooth hC hX).differentiableAt (by simp)).hasFDerivAt.clm_apply (dc v))
  have he := h3.unique (h1.congr_of_eventuallyEq e)
  have hw := congrArg (fun A : V →L[ℝ] V => A w) he
  simp at hw
  unfold cov
  rw [h2.fderiv]
  simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply]
  rw [hw]
  simp
  abel

theorem commutator (hC : ContDiffAt ℝ ∞ C p) (hX : ContDiffAt ℝ ∞ X p) 
    (hs : ∀ᶠ z in 𝓝 p, ∀ u v, C z u v = C z v u) (w v : V) :
    cov C (nab C X) p w v - cov C (nab C X) p v w =
      curve (fun z u v => C z u v) p w v (X p) := by
  have ht := hs.self_of_nhds
  have hS : fderiv ℝ (fderiv ℝ X) p w v = fderiv ℝ (fderiv ℝ X) p v w :=
    hX.isSymmSndFDerivAt (by simp) _ _
  rw [cov_formula hC hX hs,cov_formula hC hX hs,ht w v,hS]
  simp only [curve,nab,add_apply,map_add,ht (X p) w,ht (X p) v]
  abel

theorem cov_comp
    (hJ : DifferentiableAt ℝ J p)
    {S : V → V →L[ℝ] V} (hS : DifferentiableAt ℝ S p)
    (par : ∀ w v, fderiv ℝ (fun z => J z v) p w + C p w (J p v) = J p (C p w v))
    (w v : V) :
    cov C (fun z => -(S z).comp (J z)) p w v = -(cov C S p w (J p v)) := by
  have h := par w v
  rw [(hJ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) v p)).fderiv] at h
  simp at h
  have d := (hS.hasFDerivAt.clm_comp hJ.hasFDerivAt).neg
  unfold cov
  erw [d.fderiv]
  simp [← h]
  abel


section finite
variable [FiniteDimensional ℝ V]

def tr : (V →L[ℝ] V) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun L => LinearMap.trace ℝ V L.toLinearMap
    map_add' := fun A B => map_add (LinearMap.trace ℝ V) A.toLinearMap B.toLinearMap
    map_smul' := fun a L => map_smul (LinearMap.trace ℝ V) a L.toLinearMap }

theorem tr_comp (A B : V →L[ℝ] V) : tr (A.comp B) = tr (B.comp A) :=
  LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem tr_cov (C : Conn V) {S : V → V →L[ℝ] V} (hS : DifferentiableAt ℝ S p) (w : V) :
    tr (cov C S p w) = fderiv ℝ (fun z => tr (S z)) p w := by
  change _ = fderiv ℝ (tr ∘ S) p w
  rw [(tr.hasFDerivAt.comp p hS.hasFDerivAt).fderiv,cov,map_sub,map_add,tr_comp (C p w)]
  simp

theorem skew_trace {A : V →L[ℝ] V} {G : V →L[ℝ] V →L[ℝ] ℝ}
    (hp : ∀ v : V, v ≠ 0 → 0 < G v v)
    (skew : ∀ v w, G (A v) w + G v (A w) = 0) : tr A = 0 := by
  let B : V →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun v => (G v).toLinearMap
      map_add' := fun u v => LinearMap.ext fun w => by simp
      map_smul' := fun a v => LinearMap.ext fun w => by simp }
  have inj : Function.Injective B := by
    intro x y e
    by_contra ne
    apply (hp (x-y) (sub_ne_zero.mpr ne)).ne'
    change B (x-y) (x-y) = 0
    rw [map_sub B,e,sub_self]
    rfl
  let e := LinearEquiv.ofInjectiveOfFinrankEq B inj (by simp)
  have he : e.conj A.toLinearMap = -(Module.Dual.transpose A.toLinearMap) := by
    apply LinearMap.ext
    intro f
    obtain ⟨v,rfl⟩ := e.surjective f
    apply LinearMap.ext
    intro w
    simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact eq_neg_of_add_eq_zero_left (skew v w)
  have h := LinearMap.trace_conj' A.toLinearMap e
  rw [he,map_neg (LinearMap.trace ℝ (Module.Dual ℝ V)),LinearMap.trace_transpose'] at h
  change LinearMap.trace ℝ V A.toLinearMap = 0
  linarith

end finite

section Flat
variable [FiniteDimensional ℝ V] {C : Conn (T V)} {J : T V → T V →L[ℝ] T V}
    {X Y : T V → T V} {p : T V}

theorem flat_divergence (hC : ContDiffAt ℝ ∞ C p) (hJ : ContDiffAt ℝ ∞ J p)
    (hX : ContDiffAt ℝ ∞ X p) (hY : ContDiffAt ℝ ∞ Y p)
    (hs : ∀ᶠ z in 𝓝 p, ∀ u v, C z u v = C z v u)
    (par : ∀ w v, fderiv ℝ (fun z => J z v) p w + C p w (J p v) = J p (C p w v))
    (h : nab C Y =ᶠ[𝓝 p] (fun z => -(nab C X z).comp (J z)))
    (ht : (fun z => div C X z) =ᶠ[𝓝 p] (fun _ => 0)) (flat : RicciFlat C p) :
    fderiv ℝ (div C Y) p = 0 := by
  have dx := (nab_smooth hC hX).differentiableAt (by simp)
  have dy := (nab_smooth hC hY).differentiableAt (by simp)
  have hcov (w v : T V) : cov C (nab C Y) p w v = -(cov C (nab C X) p w (J p v)) := by
    have eq := cov_comp (C:=C) (hJ.differentiableAt (by simp)) dx par w v
    unfold cov at eq ⊢
    rw [h.fderiv_eq,h.self_of_nhds]
    exact eq
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨K,hK,hK0⟩ := flat v (Y p)
  obtain ⟨L,hL,hL0⟩ := flat (J p v) (X p)
  have e : K + L = -(cov C (nab C Y) p v).toLinearMap - (cov C (nab C X) p (J p v)).toLinearMap := by
    apply LinearMap.ext
    intro w
    rw [LinearMap.add_apply,hK,hL,coneCurve,← commutator hC hY hs,← commutator hC hX hs,
      hcov w v]
    simp only [LinearMap.sub_apply,LinearMap.neg_apply,ContinuousLinearMap.coe_coe]
    abel
  have t := congrArg (LinearMap.trace ℝ (T V)) e
  rw [map_add,hK0,hL0,map_sub,map_neg] at t
  change (0:ℝ) + 0 = -tr (cov C (nab C Y) p v) - tr (cov C (nab C X) p (J p v)) at t
  rw [tr_cov C dy,tr_cov C dx] at t
  change (0:ℝ) + 0 = -fderiv ℝ (div C Y) p v - fderiv ℝ (div C X) p (J p v) at t
  change div C X =ᶠ[𝓝 p] (fun _ => 0) at ht
  rw [ht.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) p).fderiv,ContinuousLinearMap.zero_apply] at t
  rw [ContinuousLinearMap.zero_apply]
  linarith

end Flat
end Extremal
