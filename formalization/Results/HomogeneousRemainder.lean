import Results.HomogeneousInverse
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000
variable {V : Set Z}

variable {C : Z → Block} {M a s : ℝ}

lemma test_inner {v u : Scalar V} {θ : Z → ℝ} (ht : ⇑v =ᵐ[volume.restrict V] θ) :
    ⟪u,v⟫ = ∫ z in V, θ z * u z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht] with z hz
  rw [hz,Real.inner_apply,mul_comm]

lemma test_force {u v : Ambient V} {G : Scalar V} {θ : Z → ℝ}
    (ht : ⇑(v none) =ᵐ[volume.restrict V] θ)
    (hd : ∀ i, ⇑(v (some i)) =ᵐ[volume.restrict V] fun z => realGrad θ z i)
    (hθ : Test V θ) (hdiv : WeakDiv C (fun i => u (some i)) G) :
    value C s u v = -⟪G+s • u none,v none⟫ := by
  have eq := hdiv θ hθ
  have hs : (∑ i : Idx, ∑ j : Idx, ∫ z in V,
      (v (some i) z * C z i j) * u (some j) z) =
      ∑ i : Idx, ∑ j : Idx, ∫ z in V,
        (realGrad θ z i * C z i j) * u (some j) z := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hd i] with z hz
    rw [hz]
  rw [value,hs,inner_add_left,real_inner_smul_left,test_inner (u:=G) ht,eq]
  ring

lemma weak_first_sub {u v : Ambient V}
    (hu : WeakFirst (u none) (fun i => u (some i)))
    (hv : WeakFirst (v none) (fun i => v (some i))) :
    WeakFirst ((u-v) none) (fun i => (u-v) (some i)) := by
  intro θ hθ i
  have h := hu θ hθ i
  have g := hv θ hθ i
  rw [← test_inner hθ.memLp.coeFn_toLp,← test_inner (hθ.partial i).memLp.coeFn_toLp] at h g ⊢
  change ⟪u (some i)-v (some i),_⟫ = -⟪u none-v none,_⟫
  rw [inner_sub_left,inner_sub_left,h,g]
  ring

theorem same_force_remainder (ho : IsOpen V) (hc : SmoothCoeff V C)
    (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    {u v : Ambient V} {G H : Scalar V}
    (hu : WeakFirst (u none) (fun i => u (some i)))
    (hv : WeakFirst (v none) (fun i => v (some i)))
    (hdu : WeakDiv C (fun i => u (some i)) G)
    (hdv : WeakDiv C (fun i => v (some i)) H)
    (he : ∀ᵐ z ∂volume.restrict V, G z + s * u none z = H z + s * v none z) :
    WeakFirst ((u-v) none) (fun i => (u-v) (some i)) ∧
      ∀ y : zeroSpace V, value C s (u-v) y.val = 0 := by
  have h : G + s • u none = H + s • v none := by
    apply Lp.ext
    filter_upwards [he,Lp.coeFn_add G (s • u none),Lp.coeFn_add H (s • v none),
      Lp.coeFn_smul s (u none),Lp.coeFn_smul s (v none)] with z hz hG hH hx hy
    rw [hG,hH,Pi.add_apply,Pi.add_apply,hx,hy]
    exact hz
  obtain ⟨b,hb⟩ := bounded_form ho C s hc hM
  have hz : b (u-v) = 0 := by
    apply on_core (b:=b) (u:=u-v)
    rintro y ⟨θ,hθ,ht,hd⟩
    rw [map_sub,sub_apply,hb,hb,test_force ht hd hθ hdu,test_force ht hd hθ hdv,h,sub_self]
  refine ⟨weak_first_sub hu hv,fun y => ?_⟩
  rw [← hb,hz]
  rfl

#print axioms same_force_remainder

end PolarVolumes.LocalLift.Sobolev.Dirichlet
