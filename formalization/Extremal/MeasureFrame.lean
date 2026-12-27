import Extremal.MeasureRadial
noncomputable section
namespace Extremal.Mass
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Module Geo Geo.Transport Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold Matrix
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3500
open P2B P3A


abbrev Y := E 3 × E 3
abbrev I3 := Fin 3 ⊕ Fin 3
abbrev I6 := Fin 1 ⊕ Index

def sep : Y ≃L[ℝ] U := LinearEquiv.toContinuousLinearEquiv {
  toEquiv := ((Equiv.prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).toEquiv
    (Equiv.refl (E 3))).trans (Equiv.prodAssoc _ _ _))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
}

theorem preserving : MeasurePreserving sep volume volume := by
  exact volume_preserving_prodAssoc.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).prod
      (MeasurePreserving.id (volume : Measure (E 3))))

def coneBasis : Basis I6 ℝ U := (Basis.singleton (Fin 1) ℝ).prod frame
def order : I6 ≃ I3 := ((Equiv.sumAssoc _ _ _).symm.trans
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)))
def enum : Basis I3 ℝ U := coneBasis.reindex order

theorem enumL (j : Fin 3) : enum (.inl j) = sep (Pi.single j 1,0) := by
  have e : ∀ k : I6, order k = .inl j → coneBasis k = sep (Pi.single j 1,0) := by
    rintro (k|k|k)
    · fin_cases k
      intro h
      have he : 0 = j := Sum.inl.inj h
      subst j
      simp only [coneBasis,Basis.prod_apply,Function.comp_apply,LinearMap.inl_apply,Basis.singleton_apply,Sum.elim_inl]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change 1 = (Pi.single 0 (1:ℝ) : E 3) 0
        simp
      · funext i
        change 0 = (Pi.single 0 (1:ℝ) : E 3) ((0:Fin 3).succAbove i)
        simp
      · rfl
    · intro h
      have he : k.succ = j := by fin_cases k <;> exact Sum.inl.inj h
      subst j
      simp only [coneBasis,frame,Basis.prod_apply,Function.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,Pi.basisFun_apply,Sum.elim_inr,Sum.elim_inl]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change 0 = (Pi.single k.succ (1:ℝ) : E 3) 0
        simp
      · funext i
        change (Pi.single k (1:ℝ) : E 2) i =
          (Pi.single k.succ (1:ℝ) : E 3) ((0:Fin 3).succAbove i)
        simp [Pi.single_apply]
      · rfl
    · intro h
      exact (Sum.inr_ne_inl h).elim
  rw [enum, Basis.reindex_apply]
  exact e _ (order.apply_symm_apply _)

theorem enumR (j : Fin 3) : enum (.inr j) = sep (0,Pi.single j 1) := by
  have he : order.symm (.inr j) = .inr (.inr j) := order.symm_apply_eq.mpr rfl
  rw [enum,Basis.reindex_apply,he]
  simp only [coneBasis,frame,Basis.prod_apply,Function.comp_apply,LinearMap.inr_apply,Pi.basisFun_apply,Sum.elim_inr]
  rfl

def gram {K : Type} (G : U →L[ℝ] U →L[ℝ] ℝ) (u t : K → U) : Matrix K K ℝ :=
  Matrix.of fun i j => G (u i) (t j)

theorem coneDet (g : P2Q.Field) (z : U) :
    (gram (Geo.Transport.metric g z) enum enum).det =
    (z.1^5)^2 * (Matrix.of fun a b => g z.2 (frame a) (frame b)).det := by
  have eq : gram (Geo.Transport.metric g z) enum enum =
      (gram (Geo.Transport.metric g z) coneBasis coneBasis).submatrix order.symm order.symm := by
    ext i j
    simp [gram, enum]
  rw [eq,Matrix.det_submatrix_equiv_self]
  have block : gram (Geo.Transport.metric g z) coneBasis coneBasis =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        (z.1^2 • (Matrix.of fun a b => g z.2 (frame a) (frame b))) := by
    ext (i|i) (j|j) <;> simp [gram,Geo.Transport.metric_eq,Fwd.Warp.G,coneBasis,
      Basis.prod_apply,Function.comp_apply,Matrix.one_apply]
    exact Subsingleton.elim _ _
  rw [block,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,Matrix.det_smul]
  simp only [Index,Fintype.card_sum,Fintype.card_fin]
  ring
def pull (G : U →L[ℝ] U →L[ℝ] ℝ) (L R : U →L[ℝ] U) :=
  gram G (fun i => L (enum i)) (fun i => R (enum i))

theorem pull_det (G : U →L[ℝ] U →L[ℝ] ℝ) (L R : U →L[ℝ] U) :
    (pull G L R).det = L.det * (gram G enum enum).det * R.det := by
  have eq : pull G L R = (LinearMap.toMatrix enum enum L.toLinearMap)ᵀ *
      gram G enum enum * LinearMap.toMatrix enum enum R.toLinearMap := by
    ext i j
    simp only [pull,gram,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
      LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
    conv_lhs =>
      rw [← enum.sum_repr (L (enum i)),← enum.sum_repr (R (enum j))]
    simp only [map_sum,map_smul,sum_apply,smul_apply, smul_eq_mul, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j' _
    apply Finset.sum_congr rfl
    intro i' _
    ring
  rw [eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix,
    LinearMap.det_toMatrix]

set_option maxHeartbeats 300000
theorem absComplex {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (J : V →L[ℝ] V) (sq : ∀ v, J (J v) = -v) : |J.det| = 1 := by
  have e : J.toLinearMap.comp J.toLinearMap = -LinearMap.id := by apply LinearMap.ext; intro x; exact sq x
  have ee := congrArg LinearMap.det e
  rw [LinearMap.det_comp,← neg_one_smul ℝ (LinearMap.id : V →ₗ[ℝ] V),LinearMap.det_smul,LinearMap.det_id] at ee
  have h1 := congrArg abs ee
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h1
  change |J.det| * |J.det| = 1 at h1
  rw [← pow_two,sq_abs] at h1
  rw [← Real.sqrt_sq_eq_abs,h1,Real.sqrt_one]

theorem blockDet (B : Matrix I3 I3 ℝ)
    (a : ∀ i j, B (.inr i) (.inl j) = -if j = i then 1 else 0)
    (b : ∀ i j, B (.inl j) (.inr i) = if j = i then 1 else 0)
    (c : ∀ i j, B (.inr i) (.inr j) = 0) :
    |B.det| = 1 := by
  let C := Matrix.of fun i j => B (.inl i) (.inl j)
  have e : B.submatrix (Equiv.refl _) (Equiv.sumComm (Fin 3) (Fin 3)) =
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) C 0 (-1) := by
    ext (i|i) (j|j) <;>
      simp [Matrix.one_apply, C, a,b,c,eq_comm]
  rw [← Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) (Equiv.sumComm (Fin 3) (Fin 3)),
    e,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,Matrix.det_neg,Matrix.det_one]
  simp
theorem scalarFactor (d r l : ℝ) (hr : 0 < r)
    (hd0 : 0 < Real.sqrt d) (hb : |l| * |(r ^ 5)^2 * d| * |l| = 1) :
    ENNReal.ofReal |l| * (ENNReal.ofReal (r^5) * ENNReal.ofReal (Real.sqrt d)) = 1 := by
  have hd : 0 < d := Real.sqrt_pos.mp hd0
  rw [abs_of_pos (by positivity : 0 < (r ^ 5)^2 * d)] at hb
  have sq1 : (|l| * (r^5 * Real.sqrt d)) ^ 2 = 1 := by
    calc
      _ = |l| * ((r ^ 5)^2 * (Real.sqrt d)^2) * |l| := by ring
      _ = _ := by rw [Real.sq_sqrt hd.le,hb]
  have h1 := congrArg Real.sqrt sq1
  rw [Real.sqrt_sq (by positivity),Real.sqrt_one] at h1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ r^5), ← ENNReal.ofReal_mul (abs_nonneg l), h1, ENNReal.ofReal_one]

theorem volumeFactor (g : P2Q.Field) (z : U)
    (hz : 0 < z.1) (hw : 0 < Vol.weight g z.2) (J L : U →L[ℝ] U)
    (sq : ∀ v, J (J v) = -v)
    (sk : ∀ u v, metric g z (J u) v = -metric g z (J v) u)
    (a : ∀ i j : Fin 3, metric g z (J (L (enum (.inr i)))) (L (enum (.inl j))) =
      -if j = i then 1 else 0)
    (c : ∀ i j : Fin 3, metric g z (J (L (enum (.inr i)))) (L (enum (.inr j))) = 0) :
    ENNReal.ofReal |L.det| * cden g z = 1 := by
  let B := pull (metric g z) (J.comp L) L
  have hb : |B.det| = 1 := by
    refine blockDet B a ?_ c
    intro i j
    change metric g z (J (L (enum (.inl j)))) (L (enum (.inr i))) = _
    rw [sk,a,neg_neg]
  let d := (Matrix.of fun i j => g z.2 (frame i) (frame j)).det
  unfold Vol.weight at hw

  have e : (J.comp L).det = J.det * L.det := LinearMap.det_comp J.toLinearMap L.toLinearMap
  unfold B at hb
  rw [pull_det,e,coneDet,abs_mul,abs_mul,abs_mul,
    absComplex _ sq,one_mul] at hb
  unfold cden Fwd.density
  exact scalarFactor d z.1 L.det hz hw hb
end Extremal.Mass
