import Results.CornerDisc
import Results.CornerLocal

noncomputable section
namespace PolarVolumes.Transverse.Label
open Area GoodCone Set Filter Topology
open PentagonToric (Vec)
open scoped ContDiff

variable {ι : Type} [Fintype ι]

/-- Two distinguished labels in affine coordinates, with the remaining index set. -/
structure Frame (v : ι → Vec) (F : Fan ι) (z : Plane) where
  q : Plane
  A : Plane ≃L[ℝ] Plane
  B : End2
  dual : ∀ x y, dot (B x) y = dot x (A y)
  det : 0 < B.det * A.toContinuousLinearMap.det
  i : Fin 2 → ι
  rest : Finset ι
  partition : ∀ (f : ι → ℝ), (∏ a, f a) = (∏ a ∈ rest, f a) * (f (i 0) * f (i 1))
  split : ∀ (f : ι → Plane), (∑ a, f a) = f (i 0) + f (i 1) + ∑ a ∈ rest, f a
  labels : ∀ t j, ℓ v z (q + A t) (i j) = t j
  axes : ∀ j, B (normal F z (i j)) = unitAxes j

namespace Frame
variable {v : ι → Vec} {F : Fan ι} {z : Plane} (U : Frame v F z)
def y (t : Plane) := U.q + U.A t
def inactive (t : Plane) := ∀ j ∈ U.rest, 0 < ℓ v z (U.y t) j
def prod (t : Plane) := ∏ j ∈ U.rest, ℓ v z (U.y t) j
def residual (k : Plane → Plane) (t : Plane) :=
  U.B ((∑ j ∈ U.rest, (1+Real.log (ℓ v z (U.y t) j)) • normal F z j) + k (U.y t))
def rem (h : Plane → ℝ) (t : Plane) :=
  (∑ j ∈ U.rest, ℓ v z (U.y t) j * Real.log (ℓ v z (U.y t) j)) + h (U.y t)

lemma relation (k : Plane → Plane) (t : Plane) :
    diagG (U.residual k) t = U.B (G v F z k (U.y t)) := by
  rw [G,U.split]
  unfold diagG residual
  simp only [y,map_add,map_smul,U.axes,U.labels]
  ext i
  fin_cases i <;> simp [unitAxes] <;> ring

lemma factor (t : Plane) :
    ∏ j, ℓ v z (U.y t) j = U.prod t * (t 0 * t 1) := by
  rw [U.partition]
  simp only [prod,y,U.labels]

lemma smooth {k : Plane → Plane} {t} (ht : U.inactive t)
    (hk : ContDiffAt ℝ ∞ k (U.y t)) : ContDiffAt ℝ ∞ (U.residual k) t := by
  have cy : ContDiff ℝ ∞ U.y := by unfold y; fun_prop
  apply U.B.contDiff.contDiffAt.comp t
  refine ContDiffAt.add (ContDiffAt.sum (fun j hj => ?_)) (hk.comp t cy.contDiffAt)
  have c : ContDiffAt ℝ ∞ (fun x => ℓ v z (U.y x) j) t := by
    unfold ℓ y form lift dot
    fun_prop
  exact (contDiffAt_const.add (c.log (ht j hj).ne')).smul contDiffAt_const

lemma smooth_rem {h : Plane → ℝ} {t} (ht : U.inactive t)
    (hh : ContDiffAt ℝ ∞ h (U.y t)) : ContDiffAt ℝ ∞ (U.rem h) t := by
  have cy : ContDiff ℝ ∞ U.y := by unfold y; fun_prop
  refine ContDiffAt.add (ContDiffAt.sum (fun j hj => ?_)) (hh.comp t cy.contDiffAt)
  have c : ContDiffAt ℝ ∞ (fun x => ℓ v z (U.y x) j) t := by
    unfold ℓ y form lift dot
    fun_prop
  exact c.mul (c.log (ht j hj).ne')

variable (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
include hh
lemma gradient {h : Plane → ℝ} {k : Plane → Plane} {t} (ht : U.inactive t)
    (dh : HasFDerivAt h (cot (k (U.y t))) (U.y t)) :
    HasFDerivAt (U.rem h) (cot (U.residual k t)) t := by
  have ha (j) (hj : j ∈ U.rest) :
      HasFDerivAt (fun x => ℓ v z x j * Real.log (ℓ v z x j))
      ((1+Real.log (ℓ v z (U.y t) j)) • cot (normal F z j)) (U.y t) := by
    have ne := (ht j hj).ne'
    have d := dl v F z hh j (U.y t)
    have m := d.mul (d.log ne)
    simp only [smul_smul,mul_inv_cancel₀ ne,one_smul] at m
    rw [add_smul,one_smul]
    exact m
  have gy : HasFDerivAt U.y U.A.toContinuousLinearMap t := U.A.hasFDerivAt.const_add U.q
  have m := ((HasFDerivAt.fun_sum ha).add dh).comp t gy
  convert m using 1
  · rfl
  ext d
  rw [cot_apply,residual,U.dual]
  rw [show ∀ x, dot x (U.A d) = cotL x (U.A d) from fun _ => rfl]
  simp only [map_add,map_sum,map_smul,add_apply,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply]
  rfl

theorem positive {h : Plane → ℝ} {k : Plane → Plane} (hk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (eq : Regular v F z h k) (t : Plane) (ht : U.y t ∈ body v z) (ha : U.inactive t)
    (hc : ContinuousAt h (U.y t)) :
    0 < Corner.disc (fderiv ℝ (U.residual k) t) t := by
  have hi (w) (hw : U.y w ∈ interior (body v z)) (i : Fin 2) : 0 < w i := by
    rw [← U.labels w i]
    exact signs v F z hh hw _
  have hd (w) (hw : U.y w ∈ interior (body v z)) :
      DifferentiableAt ℝ (U.residual k) w :=
    (U.smooth (fun j _ => signs v F z hh hw j) (hk _ (interior_subset hw))).differentiableAt (by simp)
  have cp : Continuous U.prod := by
    unfold prod
    apply continuous_finsetProd
    intro i _
    unfold ℓ form lift dot y
    fun_prop
  have e := at_face hh hk eq U.A U.B U.q _ _ (U.relation k) U.factor hi hd t ht
    (U.smooth ha (hk _ ht)) hc cp.continuousAt
  have he : 0 < U.prod t * localDisc (U.residual k) t := by
    rw [e,mul_right_comm]
    exact mul_pos U.det (Real.exp_pos _)
  exact pos_of_mul_pos_right he (Finset.prod_pos ha).le

theorem lift_near {h : Plane → ℝ} {k : Plane → Plane} (hk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (eq : Regular v F z h k) (t : Plane) (ht : U.y t ∈ body v z) (ha : U.inactive t)
    (hs : ∀ᶠ x in 𝓝 (U.y t), ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ k x ∧
      HasFDerivAt h (cot (k x)) x) :
    let b := U.residual k
    let H := U.rem h
    ∃ j : Plane → Plane,
      (∀ᶠ w in 𝓝 t, j (Corner.radial b w) = w) ∧
      ∀ᶠ r in 𝓝 (Corner.radial b t),
        Corner.radial b (j r) = r ∧
        ContDiffAt ℝ ∞ j r ∧ ContDiffAt ℝ ∞ (Corner.potential H b ∘ j) r ∧
        (∀ i, (0 ≤ r i ↔ 0 ≤ j r i) ∧ (0 < r i ↔ 0 < j r i) ∧ (r i = 0 ↔ j r i = 0)) ∧
        ((∀ i, 0 < r i) → (Corner.potential H b ∘ j) r =
          dot (fun i => Real.log (r i)) (j r) - (Corner.entropy2 (j r) + H (j r))) ∧
        HasFDerivAt (Corner.potential H b ∘ j) (cot (Corner.weights b (j r))) r ∧
        (∀ i, 0 < Corner.weights b (j r) i) := by
  apply Corner.smooth_extension _ _ t _
    (U.positive hh hk eq t ht ha hs.self_of_nhds.1.continuousAt)
  have cy : Continuous U.y := by unfold y; fun_prop
  have hi : ∀ᶠ w in 𝓝 t, U.inactive w := by
    unfold inactive
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro h
    have c : Continuous (fun w => ℓ v z (U.y w) i) := by unfold ℓ form lift dot y; fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (ha i h))
  filter_upwards [cy.continuousAt.eventually hs,hi] with w hw hn
  exact ⟨U.smooth_rem hn hw.1,U.smooth hn hw.2.1,U.gradient hh hn hw.2.2⟩

#print axioms lift_near
def adj (A : Plane ≃L[ℝ] Plane) : End2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i => dot x (A (unitAxes i))
    map_add' := by intro x y; ext i; simp [dot]; ring
    map_smul' := by intro a x; ext i; simp [dot]; ring }

omit hh in
lemma adj_eq (A : Plane ≃L[ℝ] Plane) (x d : Plane) : dot (adj A x) d = dot x (A d) := by
  have e : A d = d 0 • A (unitAxes 0) + d 1 • A (unitAxes 1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    exact plane_ext (by simp [unitAxes]) (by simp [unitAxes])
  change dot (fun i => dot x (A (unitAxes i))) d = _
  rw [e]
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit hh in
lemma adj_det (A : Plane ≃L[ℝ] Plane) :
    0 < (adj A).det * A.toContinuousLinearMap.det := by
  have e : (adj A).det = A.toContinuousLinearMap.det := by
    rw [det_two,det_two]
    have ha (i) (w) : adj A w i = dot w (A (unitAxes i)) := rfl
    simp [ha,dot,unitAxes]
    ring
  have hn : A.toContinuousLinearMap.det ≠ 0 := by
    have d : (A.symm.toContinuousLinearMap.toLinearMap.comp A.toContinuousLinearMap.toLinearMap) =
        LinearMap.id := by ext x i; simp
    have p := congrArg LinearMap.det d
    rw [LinearMap.det_comp, LinearMap.det_id] at p
    exact right_ne_zero_of_mul (ne_zero_of_eq_one p)
  rw [e]
  exact mul_self_pos.mpr hn

/-- A basis dual to the two label gradients supplies the frame. -/
def ofBasis (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2) [DecidableEq ι] (i : Fin 2 → ι) (ne : i 0 ≠ i 1)
    (A : Plane ≃L[ℝ] Plane) (hn : ∀ t j, dot (normal F z (i j)) (A t) = t j) :
    Frame v F z where
  q := A (fun _ => -1)
  A := A
  B := adj A
  dual := adj_eq A
  det := adj_det A
  i := i
  rest := (Finset.univ.erase (i 0)).erase (i 1)
  partition := by
    intro f
    have hi : i 1 ∈ Finset.univ.erase (i 0) := by simp [Ne.symm ne]
    rw [← Finset.prod_erase_mul _ f (Finset.mem_univ (i 0)),← Finset.prod_erase_mul _ f hi]
    ring
  split := by
    intro f
    have hi : i 1 ∈ Finset.univ.erase (i 0) := by simp [Ne.symm ne]
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ (i 0)),← Finset.sum_erase_add _ f hi]
    abel
  labels := by
    intro t j
    rw [affine v F z hv,← map_add,hn]
    simp
  axes := by
    intro j
    ext w
    change dot (normal F z (i j)) (A (unitAxes w)) = unitAxes j w
    rw [hn]
    simp [unitAxes,Pi.single_apply,eq_comm]

#print axioms ofBasis
end Frame
end PolarVolumes.Transverse.Label
