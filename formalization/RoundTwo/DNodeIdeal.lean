import RoundTwo.DNodeCoord
import RoundTwo.DNodeChart

/-! # Exact node quotients and their radicals -/
noncomputable section
namespace RoundTwo.DNode
open MvPolynomial Gen Cyclic

variable {n : ℕ} {k : Type} [Field k] {a : Index n → k × k} {i j : Index n}
local notation "S" => MvPolynomial (Fin 2) k

theorem h_pos (i j : Index n) : 0 < h i j := by unfold h; split <;> decide

theorem eval_zero (ha : General a) (hij : i ≠ j) {f : S} (hf : f ∈ J a i j) :
    eval (cross a i j) f = 0 := by
  obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hf
  rw [map_add, map_mul, map_mul, map_pow, map_pow, left ha i j hij, right ha i j hij,
    zero_pow (h_pos i j).ne', mul_zero, mul_zero, add_zero]

def residue (ha : General a) (hij : i ≠ j) : S ⧸ J a i j →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (aeval (cross a i j)) fun _ hf => by
    rw [aeval_eq_eval]
    exact eval_zero ha hij hf

theorem residue_mk (ha : General a) (hij : i ≠ j) (f : S) :
    residue ha hij (Ideal.Quotient.mkₐ k (J a i j) f) = eval (cross a i j) f := by
  change aeval (cross a i j) f = _
  rw [aeval_eq_eval]

theorem powers_zero (a : Index n → k × k) (i j : Index n) :
    (Ideal.Quotient.mkₐ k (J a i j) (l (a i))) ^ h i j = 0 ∧
    (Ideal.Quotient.mkₐ k (J a i j) (l (a j))) ^ h i j = 0 := by
  constructor <;> rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] <;>
    apply Ideal.subset_span <;> simp

theorem quotient_ext (ha : General a) (hij : i ≠ j)
    {R : Type} [CommRing R] [Algebra k R] {f g : S ⧸ J a i j →ₐ[k] R}
    (hi : f (Ideal.Quotient.mkₐ k (J a i j) (l (a i))) =
      g (Ideal.Quotient.mkₐ k (J a i j) (l (a i))))
    (hj : f (Ideal.Quotient.mkₐ k (J a i j) (l (a j))) =
      g (Ideal.Quotient.mkₐ k (J a i j) (l (a j)))) : f = g := by
  have eq : f.comp (Ideal.Quotient.mkₐ k (J a i j)) =
      g.comp (Ideal.Quotient.mkₐ k (J a i j)) := map_ext (ha.pair i j hij) hi hj
  apply AlgHom.ext
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (J a i j) y
  exact DFunLike.congr_fun eq p

def fieldEquiv (ha : General a) (hij : i ≠ j) (adj : Adj i j) : (S ⧸ J a i j) ≃ₐ[k] k := by
  have p := powers_zero a i j
  simp only [h, ite_eq_left adj, pow_one] at p
  apply AlgEquiv.ofAlgHom (residue ha hij) (Algebra.ofId k (S ⧸ J a i j))
  · apply AlgHom.ext
    intro r
    exact (residue ha hij).commutes r
  · apply quotient_ext ha hij <;> simp only [p.1,p.2,map_zero]

def jetMap (ha : General a) (hij : i ≠ j) (far : ¬ Adj i j) :
    S ⧸ J a i j →ₐ[k] Jets.Jet k :=
  Ideal.Quotient.liftₐ _
    (chartMap (a i) (a j) (Jets.u : Jets.Jet k) Jets.v) fun f hf => by
      obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hf
      rw [map_add, map_mul, map_mul, map_pow, map_pow, chartMap_left (ha.pair i j hij),
        chartMap_right (ha.pair i j hij), h, ite_eq_right far, Jets.u_sq, Jets.v_sq,
        mul_zero, mul_zero, add_zero]

theorem jet_coords (ha : General a) (hij : i ≠ j) (far : ¬ Adj i j) :
    jetMap ha hij far (Ideal.Quotient.mkₐ k (J a i j) (l (a i))) = Jets.u ∧
    jetMap ha hij far (Ideal.Quotient.mkₐ k (J a i j) (l (a j))) = Jets.v :=
  ⟨chartMap_left (ha.pair i j hij) _ _, chartMap_right (ha.pair i j hij) _ _⟩

def jetEquiv (ha : General a) (hij : i ≠ j) (far : ¬ Adj i j) :
    (S ⧸ J a i j) ≃ₐ[k] Jets.Jet k := by
  have p := powers_zero a i j
  simp only [h, ite_eq_right far] at p
  have c := jet_coords ha hij far
  apply AlgEquiv.ofAlgHom (jetMap ha hij far) (Jets.lift _ _ p.1 p.2)
  · apply Jets.hom_ext (K := k) (A := Jets.Jet k) <;> simp only [AlgHom.comp_apply, Jets.lift_u, Jets.lift_v, c.1, c.2, AlgHom.id_apply]
  · apply quotient_ext ha hij <;> simp only [AlgHom.comp_apply, c.1, c.2, Jets.lift_u, Jets.lift_v, AlgHom.id_apply]

theorem jet_residue (ha : General a) (hij : i ≠ j) (far : ¬ Adj i j)
    (f : S ⧸ J a i j) : Jets.residue (jetEquiv ha hij far f) = residue ha hij f := by
  have e : Jets.residue.comp (jetMap ha hij far) = residue ha hij := by
    obtain ⟨hu,hv⟩ := jet_coords ha hij far
    apply quotient_ext ha hij
    · rw [AlgHom.comp_apply,hu,residue_mk,left ha i j hij]; rfl
    · rw [AlgHom.comp_apply,hv,residue_mk,right ha i j hij]; rfl
  exact DFunLike.congr_fun e f

theorem unit_image {R T : Type} [Semiring R] [Semiring T] [Algebra k R] [Algebra k T]
    (g : R ≃ₐ[k] T) (x : R) : IsUnit x ↔ IsUnit (g x) :=
  ⟨fun h => h.map g,fun h => by simpa using h.map g.symm⟩

theorem unit (ha : General a) (i j : Index n) (hij : i ≠ j) (f : S) :
    IsUnit (Ideal.Quotient.mk (J a i j) f) ↔ eval (cross a i j) f ≠ 0 := by
  rw [← residue_mk ha hij]
  by_cases ha' : Adj i j
  · rw [← isUnit_iff_ne_zero]
    exact unit_image (fieldEquiv ha hij ha') _
  · rw [← jet_residue ha hij ha', ← Jets.unit_iff]
    exact unit_image (k := k) (T := Jets.Jet k) (jetEquiv ha hij ha') _

theorem radical (ha : General a) (i j : Index n) (hij : i ≠ j) :
    (J a i j).radical = RingHom.ker (eval (cross a i j)) := by
  ext f
  rw [RingHom.mem_ker]
  change (∃ m : ℕ, f ^ m ∈ J a i j) ↔ _
  constructor
  · rintro ⟨s,hf⟩
    have h0 := eval_zero ha hij hf
    rw [map_pow] at h0
    exact eq_zero_of_pow_eq_zero h0
  · intro hf
    rw [← residue_mk ha hij] at hf
    refine ⟨3,?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, map_pow]
    by_cases ha' : Adj i j
    · apply (fieldEquiv ha hij ha').injective
      rw [map_pow,map_zero]
      exact (congrArg (fun x : k => x ^ 3) hf).trans (zero_pow (by decide : (3 : ℕ) ≠ 0))
    · apply (jetEquiv ha hij ha').injective
      rw [map_pow,map_zero]
      rw [← jet_residue ha hij ha'] at hf
      generalize jetEquiv ha hij ha' _ = p at hf ⊢
      rw [Jets.residue_apply] at hf
      ext <;> simp [pow_succ,hf]

theorem dimension (ha : General a) (hij : i ≠ j) :
    Module.Finite k (S ⧸ J a i j) ∧
    Module.finrank k (S ⧸ J a i j) = if Adj i j then 1 else 4 := by
  by_cases e : Adj i j
  · let b := (fieldEquiv ha hij e).toLinearEquiv
    exact ⟨Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective,
      b.finrank_eq.trans (by simp [e])⟩
  · let b := (jetEquiv ha hij e).toLinearEquiv
    exact ⟨Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective,
      b.finrank_eq.trans (by simp [e, Jets.finrank])⟩

end RoundTwo.DNode
