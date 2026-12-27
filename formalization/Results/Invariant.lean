import Results.MonomialWeights

noncomputable section
namespace PolarVolumes.Moment
open Toric Reduction Reduction.Patch
open PentagonToric (Vec)
open AddMonoidAlgebra
variable {ι : Type} [Fintype ι] (v : ι → Vec)

theorem mono_add (x : ι → ℂ) (a b : lattice v) :
    mono v x (a + b) = mono v x a * mono v x b := by
  simp only [mono,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  change x i ^ (ev (v i) (a.val + b.val)).toNat = _
  rw [ev_add,Int.toNat_add (a.property i) (b.property i),pow_add]

def point (x : ι → ℂ) : AddMonoidAlgebra ℂ (lattice v) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (lattice v) {
    toFun := fun a => mono v x a.toAdd
    map_one' := by
      change (∏ i, x i ^ (ev (v i) 0).toNat) = 1
      simp [ev]
    map_mul' := fun a b => mono_add v x a.toAdd b.toAdd }

theorem point_single (x : ι → ℂ) (a : lattice v) :
    point v x (single a (1:ℂ)) = mono v x a := by
  rw [point,AddMonoidAlgebra.lift_single,one_smul]
  rfl

theorem point_eq_iff (x y : ι → ℂ) : point v x = point v y ↔ mono v x = mono v y := by
  constructor
  · intro h
    funext a
    rw [← point_single,← point_single,h]
  · intro h
    unfold point
    congr 1
    exact MonoidHom.ext (fun a => congrFun h a.toAdd)

theorem mono_kernel {G : Type} [AddCommGroup G] (E : G → ℂ) (e0 : E 0 = 1)
    (em : ∀ a b, E (a+b) = E a * E b)
    (x : ι → ℂ) (d : ι → G) (h : ∀ l : Fin 3, ∑ k, rays v k l • d k = 0) :
    mono v (fun k => E (d k)*x k) = mono v x := by
  classical
  have en (a : G) (n : ℕ) : E (n • a) = E a ^ n := by
    induction n with
    | zero => simp [e0]
    | succ n ih => rw [succ_nsmul,em,ih,pow_succ]
  have es (f : ι → G) (s : Finset ι) : E (∑ k ∈ s, f k) = ∏ k ∈ s, E (f k) := by
    induction s using Finset.induction_on with
    | empty => simp [e0]
    | @insert i s hi ih => rw [Finset.sum_insert hi,em,ih,Finset.prod_insert hi]
  funext a
  have h0 : ∑ k, ev (v k) a.val • d k = 0 := by
    have H : ∀ k, ev (v k) a.val • d k =
        a.val.1 • (rays v k 0 • d k) + a.val.2.1 • (rays v k 1 • d k) +
        a.val.2.2 • (rays v k 2 • d k) := by
      intro k
      simp only [ev,add_smul,← mul_smul]
      rw [mul_comm (v k).1,mul_comm (v k).2.1,mul_comm (v k).2.2]
      rfl
    simp only [H,Finset.sum_add_distrib,← Finset.smul_sum,h,smul_zero,add_zero]
  have he (k : ι) : E (d k) ^ (ev (v k) a.val).toNat = E (ev (v k) a.val • d k) := by
    rw [← en,← natCast_zsmul,Int.toNat_of_nonneg (a.property k)]
  simp only [mono,mul_pow,Finset.prod_mul_distrib,he,← es,h0,e0,one_mul]

theorem mono_of_projection (x y : coneShell v) (h : coneProjection v x = coneProjection v y) :
    mono v x.val = mono v y.val := by
  obtain ⟨a,ha⟩ := (projection_fibres v x y).mp h
  have hb : β v a.val = 0 := a.property
  rw [← funext ha]
  exact mono_kernel v exp exp_zero exp_add y.val a.val (fun l => congrFun hb l)

theorem mono_exp (x : ι → ℂ) (d : ι → ℝ)
    (h : ∀ l : Fin 3, ∑ k, (rays v k l : ℝ)*d k = 0) :
    mono v (fun k => (Real.exp (d k) : ℂ)*x k) = mono v x := by
  exact mono_kernel v (fun t : ℝ => (Real.exp t : ℂ)) (by simp)
    (fun a b => by simp [Real.exp_add]) x d (by simpa only [zsmul_eq_mul] using h)

end PolarVolumes.Moment
