import Results.WeightExtension

noncomputable section
namespace PolarVolumes.Transverse.Weight
open Area GoodCone Label Set Filter Topology Input
open PentagonToric (Vec)
open scoped ContDiff

variable {ι : Type} [Fintype ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
  (h : Plane → ℝ) (k : Plane → Plane)

def potential (y : Plane) := Reference.u v z y + h y
def grad (y : Plane) := Reference.g v F z y + k y

variable (hv : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < disc v F z (fderiv ℝ k) y)
    (height : ∀ i, (v i).2.2 = 1)

include hv dh in
theorem gradient (y : Plane) (hy : y ∈ interior (body v z)) :
    HasFDerivAt (potential v z h) (cot (grad v F z k y)) y := by
  have e : cot (grad v F z k y) = cot (Reference.g v F z y) + cot (k y) :=
    map_add cotL _ _
  rw [e]
  exact (Reference.grad v F z hv y hy).add (dh y (interior_subset hy))

include hv dk in
theorem smooth (y : Plane) (hy : y ∈ interior (body v z)) :
    ContDiffAt ℝ ∞ (grad v F z k) y :=
  (Reference.smooth v F z hv y hy).add (dk y (interior_subset hy))

include hv dk in
theorem hessian (y : Plane) (hy : y ∈ interior (body v z)) :
    fderiv ℝ (grad v F z k) y = M v F z (fderiv ℝ k) y :=
  (((Reference.smooth v F z hv y hy).differentiableAt (by simp)).hasFDerivAt.add
    ((dk y (interior_subset hy)).differentiableAt (by simp)).hasFDerivAt).fderiv

include hv dh dk in
theorem symmetric (y : Plane) (hy : y ∈ interior (body v z)) (d e : Plane) :
    dot (M v F z (fderiv ℝ k) y d) e = dot (M v F z (fderiv ℝ k) y e) d := by
  have g : ∀ᶠ x in 𝓝 y, HasFDerivAt (potential v z h) ((cotL ∘ grad v F z k) x) x := by
    filter_upwards [isOpen_interior.eventually_mem hy] with x hx using gradient v F z h k hv dh x hx
  rw [← hessian v F z k hv dk y hy]
  exact second_derivative_symmetric_of_eventually_of_real g
    (cotL.hasFDerivAt.comp y ((smooth v F z k hv dk y hy).differentiableAt (by simp)).hasFDerivAt)
    d e

include hv dh height in
lemma inward (y : Plane) (hy : y ∈ body v z) (hn : y ∉ interior (body v z)) :
    Tendsto (fun t : ℝ => (potential v z h ((1-t) • y) - potential v z h y)/t)
      (𝓝[>] 0) atBot := by
  let l := fun w => Reference.offset v z w + 3 * h w
  have e (w) : potential v z h w = (1/3:ℝ) * (entropy v z w + l w) := by
    rw [potential,Reference.exact_scale]
    unfold l
    ring
  have dl : DifferentiableAt ℝ l y := (Reference.offset_grad v F z hv y).differentiableAt.add
    ((dh y hy).differentiableAt.const_mul 3)
  have hs := Label.slope v height z l y (zero_label v F hv z y hy hn) dl
  refine tendsto_atBot.mpr ?_
  intro b
  filter_upwards [hs.eventually (eventually_le_atBot (3*b))] with t ht
  rw [e,e,← mul_sub,mul_div_assoc]
  linarith

include hv dh dk hd height

theorem positive (hk : IsCompact (body v z)) (y : Plane) (hy : y ∈ interior (body v z))
    (d : Plane) (hn : d ≠ 0) : 0 < dot (M v F z (fderiv ℝ k) y d) d := by
  rw [← hessian v F z k hv dk y hy]
  refine elliptic_positive hk (convex F v hv z) (zero_interior F v hv z)
    (potential v z h) (grad v F z k) ?_ (inward v F z h k hv dh height)
    (gradient v F z h k hv dh) (smooth v F z k hv dk) ?_ y hy d hn
  · exact (Reference.cont v z).continuousOn.add
      (fun w hw => (dh w hw).continuousAt.continuousWithinAt)
  · intro w hw
    rw [hessian v F z k hv dk w hw]
    exact det_pos v F z (fderiv ℝ k) hv hd w hw

omit hv dh dk hd height

def asBarrier
    (hh : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)
    (du : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dg : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hp : ∀ y ∈ body v z, 0 < disc v F z (fderiv ℝ k) y)
    (ht : ∀ i, (v i).2.2 = 1)
    (hk : IsCompact (body v z)) : Barrier (body v z) where
  compact := hk
  convex := convex F v hh z
  inside := zero_interior F v hh z
  u := potential v z h
  g := grad v F z k
  cont := (Reference.cont v z).continuousOn.add (fun y hy => (du y hy).continuousAt.continuousWithinAt)
  slope := inward v F z h k hh du ht
  grad := gradient v F z h k hh du
  smooth := smooth v F z k hh dg
  positive := by
    intro y hy d hn
    rw [hessian v F z k hh dg y hy]
    exact positive v F z h k hh du dg hp ht hk y hy d hn

include hv dk hd in
theorem smooth_entries :
    ∃ a b c : Plane → ℝ, Continuous a ∧ Continuous b ∧ Continuous c ∧
    ∀ y ∈ interior (body v z), let A := LinearMap.toMatrix' (fderiv ℝ (grad v F z k) y).toLinearMap
      a y = A⁻¹ 0 0 ∧ b y = A⁻¹ 0 1 ∧ c y = A⁻¹ 1 1 := by
  obtain ⟨a,b,c,ca,cb,cc,eq⟩ := inverse_entries v F z (fderiv ℝ k) hv
    (fun y hy => (dk y hy).continuousAt_fderiv (by simp)) hd
  refine ⟨a,b,c,ca,cb,cc,?_⟩
  intro y hy
  rw [hessian v F z k hv dk y hy]
  exact eq y hy

include dk in
/-- The compact equation is written with the labels multiplied by three,
so its smooth logarithmic correction includes the affine offset. -/
theorem regular_pos
    (e : Regular v F z (fun y => Reference.offset v z y + 3 * h y)
      (fun y => Reference.offsetGrad F z + (3:ℝ) • k y)) :
    ∀ y ∈ body v z, 0 < disc v F z (fderiv ℝ k) y := by
  intro y hy
  have he := e y hy
  have hg : HasFDerivAt (fun y => Reference.offsetGrad F z + (3:ℝ) • k y)
      ((3:ℝ) • fderiv ℝ k y) y :=
    (((dk y hy).differentiableAt (by simp)).hasFDerivAt.const_smul (3:ℝ)).const_add _
  rw [hg.fderiv] at he
  rw [disc,he]
  exact Real.exp_pos _

include hv dk in
theorem regular_entries
    (e : Regular v F z (fun y => Reference.offset v z y + 3 * h y)
      (fun y => Reference.offsetGrad F z + (3:ℝ) • k y)) :
    ∃ a b c : Plane → ℝ, Continuous a ∧ Continuous b ∧ Continuous c ∧
    ∀ y ∈ interior (body v z), let A := LinearMap.toMatrix' (fderiv ℝ (grad v F z k) y).toLinearMap
      a y = A⁻¹ 0 0 ∧ b y = A⁻¹ 0 1 ∧ c y = A⁻¹ 1 1 :=
  smooth_entries v F z k hv dk (regular_pos v F z h k dk e)

#print axioms extend
#print axioms J_bound
#print axioms spec
#print axioms det_pos
#print axioms entries
#print axioms inverse_entries
#print axioms reference_pos
#print axioms gradient
#print axioms hessian
#print axioms symmetric
#print axioms inward
#print axioms positive
#print axioms asBarrier
#print axioms smooth_entries
#print axioms regular_pos
#print axioms regular_entries

include hv dh dk hd height in
theorem axes (hk : IsCompact (body v z)) (y : Plane) (hy : y ∈ interior (body v z)) :
    let A := M v F z (fderiv ℝ k) y
    A (Pi.single 0 1) 1 = A (Pi.single 1 1) 0 ∧
      0 < A (Pi.single 0 1) 0 ∧ 0 < A (Pi.single 1 1) 1 := by
  let e : Plane := Pi.single 0 1
  let f : Plane := Pi.single 1 1
  have h₁ := symmetric v F z h k hv dh dk y hy e f
  have h₂ := positive v F z h k hv dh dk hd height hk y hy e (by simp [e])
  have h₃ := positive v F z h k hv dh dk hd height hk y hy f (by simp [f])
  simpa [e,f,dot] using And.intro h₁ (And.intro h₂ h₃)

omit [Fintype ι] in
theorem inverse_legendre {K : Set Plane} (U : Barrier K) (x : Plane) :
    (LinearMap.toMatrix' (fderiv ℝ U.g (U.q x)).toLinearMap)⁻¹ =
      LinearMap.toMatrix' (fderiv ℝ U.q x).toLinearMap := by
  obtain ⟨e,he⟩ := U.equivalence x
  rw [(U.inverse_derivative x e he).fderiv,← he]
  apply Matrix.inv_eq_right_inv
  rw [← LinearMap.toMatrix'_comp]
  have eq : e.toContinuousLinearMap.toLinearMap.comp e.symm.toContinuousLinearMap.toLinearMap =
      (LinearMap.id : Plane →ₗ[ℝ] Plane) := by
    ext d
    simp
  rw [eq]
  simp

include hv dh dk hd height in
theorem primal_entries (hk : IsCompact (body v z)) :
    let U := asBarrier v F z h k hv dh dk hd height hk
    ∃ a b c : Plane → ℝ, Continuous a ∧ Continuous b ∧ Continuous c ∧
    ∀ x, let A := LinearMap.toMatrix' (fderiv ℝ U.q x).toLinearMap
      a (U.q x) = A 0 0 ∧ b (U.q x) = A 0 1 ∧ c (U.q x) = A 1 1 := by
  let U := asBarrier v F z h k hv dh dk hd height hk
  obtain ⟨a,b,c,ca,cb,cc,he⟩ := smooth_entries v F z k hv dk hd
  refine ⟨a,b,c,ca,cb,cc,?_⟩
  intro x
  rw [← inverse_legendre U x]
  exact he (U.q x) (U.mem x)

#print axioms axes
#print axioms inverse_legendre
#print axioms primal_entries
end PolarVolumes.Transverse.Weight

