import Results.WeakPolynomial

noncomputable section
namespace PolarVolumes.PolyCore
open Area Gap Filter Topology MeasureTheory Set Linearization.Model
open scoped ContDiff
variable {R a b : ℝ} {n m : ℕ} {f : poly}

lemma term_size {g : poly} (hr : 1 ≤ R) (hg : Size R m b g.val)
    (hf : Size R n a f.val) (i j : I) :
    Size R (m+n) (((m:ℝ)+n)^2*b*a) (term i j g f).val := by
  apply ((hg.mul (hf.deriv hr j)).deriv hr i).mono le_rfl
  push_cast
  have hn := hf.nonneg hr
  have hb := hg.nonneg hr
  calc
    _ ≤ ((m:ℝ)+n)*(b*(((m:ℝ)+n)*a)) := by gcongr; linarith
    _ = _ := by ring

lemma Size.neg {u : Plane → ℝ} (h : Size R n a u) : Size R n a (-u) := by
  have hh := (Size.const (R:=R) (-1)).mul h
  change Size R n a (fun x => -u x)
  simpa only [zero_add,abs_neg,abs_one,one_mul,neg_one_mul] using hh

lemma step_size {d : I → I → poly} (hr : 1 ≤ R) (hd : ∀ i j, Size R m b (d i j).val)
    (hf : Size R n a f.val) :
    Size R (m+n) ((4*b)*((m:ℝ)+n)^2*a) (elliptic d f).val := by
  have h (i j : I) := term_size hr (hd i j) hf i j
  exact ((((h 0 0).add (h 0 1)).add (h 1 0)).add (h 1 1)).neg.mono
    (by simp) (le_of_eq (by ring))

lemma iter_size {d : I → I → poly} (hr : 1 ≤ R) (hm : 1 ≤ m)
    (hd : ∀ i j, Size R m b (d i j).val) (hf : Size R n a f.val) (k : ℕ) :
    Size R (k*m+n) ((4*b*(m:ℝ)^2)^k * a * ((n+k).factorial:ℝ)^2)
      ((elliptic d)^[k] f).val := by
  have ha := hf.nonneg hr
  have hb := (hd 0 0).nonneg hr
  induction k with
  | zero =>
    simp only [zero_mul,zero_add,add_zero,pow_zero,one_mul,Function.iterate_zero_apply]
    have h : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    exact hf.mono le_rfl (le_mul_of_one_le_right ha (one_le_pow₀ h))
  | succ k ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc n k 1, Nat.factorial_succ]
    apply (step_size hr hd ih).mono (by rw [Nat.succ_mul]; omega)
    have h : (m:ℝ)+(k*m+n:ℕ) ≤ (m:ℝ)*(n+k+1:ℕ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by exact_mod_cast hm)
        (Nat.cast_nonneg (α:=ℝ) n)]
    calc
      _ ≤ (4*b)*((m:ℝ)*(n+k+1:ℕ))^2*
          ((4*b*(m:ℝ)^2)^k * a * ((n+k).factorial:ℝ)^2) := by gcongr
      _ = _ := by rw [Nat.cast_mul,pow_succ]; ring

lemma fact_bound (n k : ℕ) :
    ((n+k).factorial:ℝ)^2 ≤ 4^n * (n.factorial:ℝ)^2 * 4^k * ((2*k).factorial:ℝ) := by
  have hh : (n+k).factorial ≤ 2^(n+k)*n.factorial*k.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial]
    gcongr
    exact Nat.choose_le_two_pow _ _
  have hk : k.factorial*k.factorial ≤ (2*k).factorial := by
    rw [two_mul,← Nat.add_choose_mul_factorial_mul_factorial]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega)))
  have h : ((n+k).factorial)^2 ≤ 4^n*n.factorial^2*4^k*(2*k).factorial := by
    calc
      _ ≤ (2^(n+k)*n.factorial*k.factorial)^2 := Nat.pow_le_pow_left hh _
      _ = 4^n*n.factorial^2*4^k*(k.factorial*k.factorial) := by
        rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm (n+k) 2, pow_mul,pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  exact_mod_cast h

lemma uniform_size (d : I → I → poly) (hr : 1 ≤ R) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ b : ℝ, 0 ≤ b ∧ ∀ i j, Size R m b (d i j).val := by
  choose N C h using fun i j => sized (d i j) R hr
  let M := ∑ i, ∑ j, N i j
  let B := ∑ i, ∑ j, C i j
  have pos (i j) := (h i j).nonneg hr
  refine ⟨1+M,by omega,B,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pos i j,?_⟩
  intro i j
  apply (h i j).mono
  · have e : N i j ≤ M :=
      (Finset.single_le_sum (f:=N i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun k => ∑ l, N k l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega
  · exact (Finset.single_le_sum (f:=C i) (fun j _ => pos _ j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun k => ∑ l, C k l)
        (fun i _ => Finset.sum_nonneg fun j _ => pos i j) (Finset.mem_univ i))

theorem elliptic_growth {K : Set Plane} (hk : IsCompact K) (d : I → I → poly) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ u : poly, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖massMap hk ((elliptic d)^[k] u)‖ ≤ C * S^k * ((2*k).factorial : ℝ) := by
  obtain ⟨R₀,hR₀⟩ := hk.exists_bound_of_continuousOn (f:=fun x => x) continuousOn_id
  let R := max 1 R₀
  have hr : 1 ≤ R := le_max_left _ _
  obtain ⟨m,hm,b,hb,hd⟩ := uniform_size d hr
  let M := 4*b*(m:ℝ)^2
  have hM : 0 ≤ M := by unfold M; positivity
  let μ := (volume : Measure Plane).restrict K
  let : IsFiniteMeasure μ := ⟨by simp only [μ,Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  let L₀ := (measureUnivNNReal μ : ℝ) ^ ((2:ENNReal).toReal⁻¹)
  have hl : 0 ≤ L₀ := by unfold L₀; positivity
  refine ⟨4*M,by positivity,fun u => ?_⟩
  obtain ⟨n,a,hf⟩ := sized u R hr
  have ha := hf.nonneg hr
  refine ⟨L₀*a*4^n*(n.factorial:ℝ)^2,by positivity,fun k => ?_⟩
  let q := (elliptic d)^[k] u
  have hs := iter_size (f:=u) hr hm hd hf k
  calc
    _ ≤ L₀*(M^k*a*((n+k).factorial:ℝ)^2) := by
      refine Lp.norm_le_of_ae_bound (f:=massMap hk q) (by positivity) ?_
      filter_upwards [ae_restrict_mem hk.measurableSet,
        realize_ae hk tests.subtype (fun u => (tests_smooth u).continuous) (incl q)] with x hx he
      change massMap hk q x = q.val x at he
      change ‖massMap hk q x‖ ≤ _
      rw [he]
      exact hs.eval ((hR₀ x hx).trans (le_max_right _ _))
    _ ≤ L₀*(M^k*a*(4^n*(n.factorial:ℝ)^2*4^k*((2*k).factorial:ℝ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fact_bound n k)
        (by positivity)) hl
    _ = _ := by rw [mul_pow 4 M]; ring

#print axioms iter_size
#print axioms fact_bound
#print axioms elliptic_growth
end PolarVolumes.PolyCore
