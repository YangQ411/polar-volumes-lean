import Results.ReferenceEntropy

noncomputable section
namespace PolarVolumes.Transverse.Input
open Area Set MeasureTheory Filter Topology Label GoodCone
open PentagonToric (Vec)

def ricci (f : Plane → ℝ) (p : Plane → Plane) (x : Plane) :=
  Real.log (9 * Real.exp (-3 * f x) / jacobian p x)

variable {K : Set Plane} {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

theorem compare_mass (T : Target K) (A : Primal K f p) (B : Primal K f₀ p₀)
    {a : ℝ} (he : ∀ x, Real.exp a * jacobian p₀ x ≤ jacobian p x) : a ≤ 0 := by
  have h := integral_mono ((B.mass T).1.const_mul (Real.exp a)) (A.mass T).1 he
  rw [integral_const_mul,(A.mass T).2,(B.mass T).2] at h
  have hp : 0 < volume.real K := T.balanced.1
  exact Real.exp_le_one_iff.mp (le_of_mul_le_mul_right (by simpa using h) hp)

theorem shift_bound (T : Target K) (A : Primal K f p) (B : Primal K f₀ p₀)
    {c M : ℝ} (he : ∀ x, |Real.log (jacobian p x / jacobian p₀ x) - c| ≤ M) :
    |c| ≤ M ∧ ∀ x, Real.exp (-(2*M)) ≤ jacobian p x / jacobian p₀ x ∧
      jacobian p x / jacobian p₀ x ≤ Real.exp (2*M) := by
  have h₁ : c-M ≤ 0 := by
    apply compare_mass T A B
    intro x
    rw [← le_div_iff₀ (B.det_pos x),← Real.le_log_iff_exp_le (div_pos (A.det_pos _) (B.det_pos _))]
    linarith [(abs_le.mp (he x)).1]
  have h₂ : -c-M ≤ 0 := by
    apply compare_mass T B A
    intro x
    rw [← le_div_iff₀ (A.det_pos x),← Real.le_log_iff_exp_le (div_pos (B.det_pos _) (A.det_pos _)),
      Real.log_div (B.det_pos _).ne' (A.det_pos _).ne']
    have h := (abs_le.mp (he x)).2
    rw [Real.log_div (A.det_pos _).ne' (B.det_pos _).ne'] at h
    linarith
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  intro x
  rw [← Real.le_log_iff_exp_le (div_pos (A.det_pos _) (B.det_pos _)),
      ← Real.log_le_iff_le_exp (div_pos (A.det_pos _) (B.det_pos _))]
  exact ⟨by linarith [(abs_le.mp (he x)).1],by linarith [(abs_le.mp (he x)).2]⟩

theorem uniform_ratio (T : Target K) (B : Primal K f₀ p₀)
    {P : ℝ} (hp : ∀ x, |ricci f₀ p₀ x| ≤ P) {s : ℝ} (hs : 0 < s) :
    ∃ D : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Ico s 1 → Primal K f p → Equation f f₀ p p₀ t c → Normalized f f₀ p₀ →
      |c| ≤ D ∧ ∀ x, Real.exp (-(2*D)) ≤ jacobian p x / jacobian p₀ x ∧
      jacobian p x / jacobian p₀ x ≤ Real.exp (2*D) := by
  obtain ⟨M,hM⟩ := uniform T B hs
  refine ⟨P+3*M,?_⟩
  intro t c f p ht A he hn
  apply shift_bound T A B
  intro x
  have h := hM t c f p ht A he hn x
  rw [he x,add_sub_cancel_right]
  change |ricci f₀ p₀ x - 3*t*(f x-f₀ x)| ≤ _
  apply (abs_sub _ _).trans
  apply add_le_add (hp x)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),abs_of_pos (hs.trans_le ht.1),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans h)
    (by norm_num)

def First (f₀ : Plane → ℝ) (p p₀ : Plane → Plane) (τ c : ℝ) :=
  ∀ x, Real.log (jacobian p x / jacobian p₀ x) = τ * ricci f₀ p₀ x + c

theorem first_ratio (T : Target K) (B : Primal K f₀ p₀)
    {P : ℝ} (hp : ∀ x, |ricci f₀ p₀ x| ≤ P) :
    ∀ (τ c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      τ ∈ Icc (0:ℝ) 1 → Primal K f p → First f₀ p p₀ τ c →
      |c| ≤ P ∧ ∀ x, Real.exp (-(2*P)) ≤ jacobian p x / jacobian p₀ x ∧
      jacobian p x / jacobian p₀ x ≤ Real.exp (2*P) := by
  intro τ c f p ht A he
  apply shift_bound T A B
  intro x
  rw [he x,add_sub_cancel_right,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hp x)

namespace Reference
variable {ι : Type} [Fintype ι]

lemma rank_one_sum (a : ι → Plane) (r : ι → ℝ) :
    2 * (∑ i, r i • outer (a i)).det =
      ∑ i, ∑ j, r i * r j * (wedge (a i) (a j))^2 := by
  have hv (d : Plane) (j : Fin 2) :
      (∑ i, r i • outer (a i)) d j = ∑ i, r i * (dot (a i) d * a i j) := by
    rw [sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  let σ (i j : ι) := (r i * (a i 0 * a i 0)) * (r j * (a j 1 * a j 1))
      - (r i * (a i 1 * a i 0)) * (r j * (a j 0 * a j 1))
  have e : (∑ i, r i • outer (a i)).det = ∑ i, ∑ j, σ i j := by
    rw [det_two,hv,hv,hv,hv]
    simp only [σ,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
    simp [dot]
  rw [e,two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold σ wedge
  ring

variable [DecidableEq ι] (v : ι → Vec) (F : Fan ι) (z : Plane)

/-- Cleared determinant obtained from the squared 2 by 2 minors, valid on every face. -/
def minor (y : Plane) (i j : ι) : ℝ :=
  if i = j then 0 else
  (∏ k ∈ (Finset.univ.erase i).erase j, ℓ v z y k) * (wedge (normal F z i) (normal F z j))^2

def disc (y : Plane) := (∑ i, ∑ j, minor v F z y i j) / 2

lemma disc_formula (y : Plane) (hy : ∀ i, ℓ v z y i ≠ 0) :
    disc v F z y = (∏ i, ℓ v z y i) * (∑ i, (ℓ v z y i)⁻¹ • outer (normal F z i)).det := by
  rw [disc,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_assoc,mul_comm _ 2,rank_one_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp [minor,wedge,mul_comm]
  rw [minor,ite_eq_right h,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ j⟩)]
  have hi := hy i
  have hj := hy j
  field_simp

lemma disc_continuous : Continuous (disc v F z) := by
  unfold disc
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  unfold minor
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact continuous_const
  simp only [ite_eq_right h]
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro k _
  unfold ℓ form lift dot
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
lemma wedge_next (i : ι) :
    wedge (normal F z i) (normal F z (F.next i)) = 9 * F.slack i z := by
  have h := F.rot i ![1,0]
  have k := F.rot i ![0,1]
  simp [wedge,dot] at h k
  have u : F.u i 0 = F.p (F.next i) 1 - F.p i 1 := by linarith
  simp [wedge,normal,Fan.slack,dot,u,h]
  ring

theorem disc_pos [Nonempty ι] (hz : z ∈ interior F.body)
    (hg : good v F.next) (y : Plane) (hy : y ∈ body v z) : 0 < disc v F z y := by
  have nn (i j : ι) : 0 ≤ minor v F z y i j := by
    rw [minor]
    split
    · exact le_rfl
    exact mul_nonneg (Finset.prod_nonneg (fun k _ => mul_nonneg (by norm_num) (hy k))) (sq_nonneg _)
  have hn : lift z y ≠ 0 := by
    intro h
    have ey : y = 0 := congrArg Prod.snd h
    simp [lift,ey,dot] at h
  obtain ⟨i,w,_,hi⟩ := hg (lift z y) hy hn
  have hw : 0 < wedge (normal F z i) (normal F z (F.next i)) := by
    rw [wedge_next]
    exact mul_pos (by norm_num) ((F.interior_iff _).mp hz i)
  have hne : i ≠ F.next i := by
    intro e
    rw [← e] at hw
    simp [wedge,mul_comm] at hw
  refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => nn _ _))
    ⟨i,Finset.mem_univ i,Finset.sum_pos' (fun _ _ => nn i _)
    ⟨F.next i, Finset.mem_univ _,?_⟩⟩) (by norm_num)
  rw [minor, ite_eq_right hne]
  refine mul_pos (Finset.prod_pos ?_) (sq_pos_of_pos hw)
  intro k hk
  simp only [Finset.mem_erase] at hk
  refine mul_pos (by norm_num) (lt_of_le_of_ne (hy k) ?_)
  exact fun e => (hi k e.symm).elim hk.2.1 hk.1

def potential (y : Plane) :=
  Real.log (disc v F z y / rhs v z (offset v z) (fun _ => offsetGrad F z) y)

theorem potential_continuous [Nonempty ι] (hz : z ∈ interior F.body)
    (hg : good v F.next) : ContinuousOn (potential v F z) (body v z) := by
  have hr : Continuous (rhs v z (offset v z) (fun _ => offsetGrad F z)) := by
    unfold rhs offset ℓ form lift dot
    fun_prop
  have hp (y : Plane) : 0 < rhs v z (offset v z) (fun _ => offsetGrad F z) y :=
    Real.exp_pos _
  exact ((disc_continuous v F z).continuousOn.div hr.continuousOn
    (fun y _ => (hp y).ne')).log (fun y hy => (div_pos (disc_pos v F z hz hg y hy) (hp y)).ne')

variable (T : Target (body v z)) (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)

theorem potential_identity (x : Plane) :
    let U := barrier v F z T height hv
    ricci U.ψ U.q x = potential v F z (U.q x) := by
  let U := barrier v F z T height hv
  let y := U.q x
  let k := fun _ : Plane => offsetGrad F z
  have hy : y ∈ interior (body v z) := U.mem x
  have eq : g v F z y = x := U.right x
  have hG : G v F z k y = (3:ℝ) • x := by
    rw [← eq]
    unfold g k
    rw [smul_smul]
    norm_num
  have hr : rhs v z (offset v z) k y = (∏ i, ℓ v z y i) * Real.exp (3 * U.ψ x) := by
    rw [rhs,exp_identity v F z hv _ _ hy,hG]
    change _ = _ * Real.exp (3 * (dot x y - u v z y))
    rw [exact_scale]
    congr 2
    simp [dot]
    ring
  have hj : jacobian U.q x = (fderiv ℝ (g v F z) y).det⁻¹ := by
    obtain ⟨e,he⟩ := U.equivalence x
    rw [jacobian,(U.inverse_derivative x e he).fderiv,ContinuousLinearEquiv.det_coe_symm,he]
    rfl
  have hd (A : End2) : ((1/3:ℝ) • A).det = A.det / 9 := by
    simp [det_two]
    ring
  have hn : (∏ i, ℓ v z y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (signs v F z hv hy i).ne'
  change Real.log (9 * Real.exp (-3 * U.ψ x) / jacobian U.q x) =
    Real.log (disc v F z y / rhs v z (offset v z) k y)
  rw [hr,hj,matrix v F z hv y hy,hd,disc_formula v F z y (fun i => (signs v F z hv hy i).ne'),
    neg_mul,Real.exp_neg,div_inv_eq_mul]
  congr 1
  field_simp

theorem bounded [Nonempty ι] (hz : z ∈ interior F.body) (hg : good v F.next) :
    let U := barrier v F z T height hv
    ∃ P : ℝ, ∀ x, |ricci U.ψ U.q x| ≤ P := by
  obtain ⟨P,hP⟩ := T.compact.exists_bound_of_continuousOn (potential_continuous v F z hz hg)
  refine ⟨P,fun x => ?_⟩
  rw [potential_identity v F z T height hv x]
  exact hP _ (interior_subset ((barrier v F z T height hv).mem x))

/-- Bounds for the unshifted entropy reference on both paths. -/
def RatioReady (v : ι → Vec) (z : Plane) :=
  ∃ (f₀ : Plane → ℝ) (p₀ : Plane → Plane), Primal (body v z) f₀ p₀ ∧
    Oscillation.Transform (body v z) (u v z) f₀ ∧
    (∃ P : ℝ, (∀ x, |ricci f₀ p₀ x| ≤ P) ∧
      ∀ (τ c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      τ ∈ Icc (0:ℝ) 1 → Primal (body v z) f p → First f₀ p p₀ τ c →
      |c| ≤ P ∧ ∀ x, Real.exp (-(2*P)) ≤ jacobian p x / jacobian p₀ x ∧
        jacobian p x / jacobian p₀ x ≤ Real.exp (2*P)) ∧
    ∀ s : ℝ, 0 < s →
      ∃ D : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Ico s 1 → Primal (body v z) f p → Equation f f₀ p p₀ t c → Normalized f f₀ p₀ →
      |c| ≤ D ∧ ∀ x, Real.exp (-(2*D)) ≤ jacobian p x / jacobian p₀ x ∧
        jacobian p x / jacobian p₀ x ≤ Real.exp (2*D)

include T hv height in
theorem ratio_ready [Nonempty ι] (hz : z ∈ interior F.body) (hg : good v F.next) :
    RatioReady v z := by
  let U := barrier v F z T height hv
  obtain ⟨P,hP⟩ := bounded v F z T height hv hz hg
  exact ⟨U.ψ,U.q,U.primal,U.transform,⟨P,hP,first_ratio T U.primal hP⟩,
    fun _ hs => uniform_ratio T U.primal hP hs⟩

omit [Fintype ι] [DecidableEq ι] in
theorem pentagon_ratio :
    ∃ y, Comparison.Statement PentagonGeometry.fan y 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction y) ∧
      RatioReady PentagonToric.ray y := by
  obtain ⟨y,h,m,T,_⟩ := Input.pentagon
  refine ⟨y,h,m,ratio_ready _ _ _ T PentagonToric.height_one GoodCone.Pentagon.dual_eq h.1 ?_⟩
  rw [show PentagonGeometry.fan.next = PentagonToric.nextIndex by funext i; fin_cases i <;> rfl]
  exact GoodCone.Pentagon.all_faces

omit [Fintype ι] [DecidableEq ι] in
theorem hexagon_ratio :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      RatioReady HexagonToric.ray ![1,3*a] := by
  obtain ⟨a,ha,he,h,m,T,_⟩ := Input.hexagon
  refine ⟨a,ha,he,h,m,ratio_ready _ _ _ T HexagonToric.height_one GoodCone.Hexagon.dual_eq h.1 ?_⟩
  rw [show HexagonFan.fan.next = HexagonToric.nextIndex by funext i; fin_cases i <;> rfl]
  exact GoodCone.Hexagon.all_faces

#print axioms shift_bound
#print axioms first_ratio
#print axioms uniform_ratio
#print axioms rank_one_sum
#print axioms disc_formula
#print axioms disc_pos
#print axioms potential_continuous
#print axioms potential_identity
#print axioms bounded
#print axioms ratio_ready
#print axioms pentagon_ratio
#print axioms hexagon_ratio
end Reference
end PolarVolumes.Transverse.Input

