import Results.FaceMonoid
import Results.LinkChart

noncomputable section
namespace PolarVolumes.Moment
open Toric Reduction Reduction.Patch
open PentagonToric (Vec det)
open scoped Classical
variable {ι : Type} [Fintype ι] (v : ι → Vec)

def mono (x : ι → ℂ) (a : lattice v) := ∏ k, (x k) ^ (ev (v k) a.val).toNat

def logPhase (z : ℂ) : ℝ × U := (Real.log ‖z‖, angle z)

@[simp] theorem logPhase_one : logPhase 1 = 0 := by
  have h := angle_pos 1 one_pos
  simp at h
  simp [logPhase,h]

theorem logPhase_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logPhase (x*y) = logPhase x + logPhase y := by
  apply Prod.ext
  · exact (congrArg Real.log (norm_mul x y)).trans (Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy))
  · change angle (x*y) = angle x + angle y
    apply exp_inj
    apply mul_left_cancel₀ (show (‖x*y‖ : ℂ) ≠ 0 by simp [hx,hy])
    rw [phase_eq,exp_add,norm_mul,Complex.ofReal_mul,mul_mul_mul_comm,phase_eq,phase_eq]

theorem logPhase_pow (z : ℂ) (n : ℕ) (hn : z^n ≠ 0) :
    logPhase (z^n) = n • logPhase z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hn ⊢
    obtain ⟨h,l⟩ := mul_ne_zero_iff.mp hn
    rw [logPhase_mul h l,ih h,add_smul,one_smul]

omit [Fintype ι] in
theorem logPhase_prod (x : ι → ℂ) (s : Finset ι) (hn : ∏ k ∈ s, x k ≠ 0) :
    logPhase (∏ k ∈ s, x k) = ∑ k ∈ s, logPhase (x k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hn ⊢
    obtain ⟨h,l⟩ := mul_ne_zero_iff.mp hn
    rw [logPhase_mul h l,ih l,Finset.sum_insert hi]

def weight (z : ι → ℂ) (m : Vec) : ℝ × U :=
  ∑ k, ev (v k) m • logPhase (z k)

theorem weight_shift (x : ι → ℂ) (m c : Vec) (n : ℕ) :
    weight v x (m+n • c) = weight v x m + n • weight v x c := by
  simp only [weight,ev_add,ev_nat,add_smul,mul_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum]
  simp

theorem mono_ne (x : ι → ℂ) (a : lattice v) :
    mono v x a ≠ 0 ↔ ∀ k, x k = 0 → ev (v k) a.val = 0 := by
  rw [mono,Finset.prod_ne_zero_iff]
  constructor
  · intro h k hk
    have he := h k (Finset.mem_univ _)
    rw [hk] at he
    by_contra e
    have h₀ := a.property k
    exact he (zero_pow (by omega))
  · intro h k _
    by_cases he : x k = 0
    · simp [h k he]
    exact pow_ne_zero _ he

theorem mono_weight (x : ι → ℂ) (a : lattice v) (h : mono v x a ≠ 0) :
    logPhase (mono v x a) = weight v x a.val := by
  unfold mono at h ⊢
  rw [logPhase_prod _ _ h]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [logPhase_pow _ _ (Finset.prod_ne_zero_iff.mp h k hk)]
  rw [← natCast_zsmul (logPhase (x k)) (ev (v k) a.val).toNat,Int.toNat_of_nonneg (a.property k)]

theorem compare_nonzero (x y : ι → ℂ) (eq : mono v x = mono v y) (a : lattice v)
    (h : ∀ k, x k = 0 → ev (v k) a.val = 0) :
    (∀ k, y k = 0 → ev (v k) a.val = 0) ∧ weight v x a.val = weight v y a.val := by
  have hx := (mono_ne v x a).mpr h
  have hy : mono v y a ≠ 0 := eq ▸ hx
  exact ⟨(mono_ne v y a).mp hy,by rw [← mono_weight v x a hx,← mono_weight v y a hy,eq]⟩

theorem test (x y : ι → ℂ) (eq : mono v x = mono v y)
    (c m : Vec) (hc : ∀ k, 0 ≤ ev (v k) c)
    (hm : ∀ k, ev (v k) c = 0 → 0 ≤ ev (v k) m)
    (hx : ∀ k, x k = 0 → ev (v k) c = 0 ∧ ev (v k) m = 0) :
    (∀ k, y k = 0 → ev (v k) c = 0 ∧ ev (v k) m = 0) ∧ weight v x m = weight v y m := by
  obtain ⟨n,hn⟩ := shift_nonnegative v m c hc hm
  obtain ⟨e,h⟩ := compare_nonzero v x y eq ⟨c,hc⟩ (fun k hk => (hx k hk).1)
  obtain ⟨e',h'⟩ := compare_nonzero v x y eq ⟨_,hn⟩ (fun k hk => by
    simp only [ev_add,ev_nat,(hx k hk).1,(hx k hk).2,mul_zero,add_zero])
  change weight v x (m+n • c) = weight v y (m+n • c) at h'
  change weight v x c = weight v y c at h
  rw [weight_shift,weight_shift,h] at h'
  refine ⟨fun k hk => ⟨e k hk,?_⟩,add_right_cancel h'⟩
  have he : ev (v k) (m+n • c) = 0 := e' k hk
  rw [ev_add,ev_nat,e k hk,mul_zero,add_zero] at he
  exact he

end PolarVolumes.Moment
