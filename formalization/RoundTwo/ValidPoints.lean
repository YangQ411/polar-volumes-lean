import RoundTwo.DBase
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Universal property of the entire affine critical localization -/
noncomputable section
namespace RoundTwo.ValidPoints
open MvPolynomial Gen
variable {n : ℕ} {k : Type} [Field k] [CharZero k] (a : Index n → k × k)

abbrev π : MvPolynomial (Fin 2) k →ₐ[k] Valid a :=
  (IsScalarTower.toAlgHom k (A a) (Valid a)).comp (Ideal.Quotient.mkₐ k (I a))

def coord (i : Fin 2) : Valid a := π a (X i)

variable {B : Type} [CommRing B] [Algebra k B]
def xy (f : Valid a →ₐ[k] B) := (f (coord a 0), f (coord a 1))

theorem evaluate (f : Valid a →ₐ[k] B) :
    aeval ![(xy a f).1, (xy a f).2] = f.comp (π a) := by
  ext i
  fin_cases i <;> simp [xy,coord]

theorem ext_points {f g : Valid a →ₐ[k] B} (he : xy a f = xy a g) : f = g := by
  apply IsLocalization.algHom_ext (.powers (nd a))
  apply Ideal.Quotient.algHom_ext
  change f.comp (π a) = g.comp (π a)
  rw [← evaluate, ← evaluate,he]

omit [CharZero k] in
theorem specialize_eval (x : B × B) (p : MvPolynomial (Fin 2) k) :
    Clearing.atPair x (MvPolynomial.map (algebraMap k B) p) = aeval ![x.1,x.2] p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [Clearing.atPair]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul]; simp [Clearing.atPair]

variable [Algebra ℚ B]

theorem condition (x : B × B) :
    Clearing.localized (σ n) (Cyclic.specialize a (algebraMap k B)) 0 x ↔
    IsUnit (aeval ![x.1,x.2] (N a * D a)) ∧
      ∀ j, aeval ![x.1,x.2] (F a j) = 0 := by
  simp only [Clearing.localized,N,D,F,← specialize_eval, map_mul,
    Cyclic.map_N,Cyclic.map_D,Cyclic.map_F]

theorem solution (f : Valid a →ₐ[k] B) :
    Clearing.localized (σ n) (Cyclic.specialize a (algebraMap k B)) 0 (xy a f) := by
  rw [condition, evaluate]
  constructor
  · exact (IsLocalization.Away.algebraMap_isUnit (S := Valid a) (nd a)).map f
  · intro j
    have hj : F a j ∈ I a := Ideal.subset_span (by fin_cases j <;> simp)
    change f (algebraMap (A a) (Valid a) (Ideal.Quotient.mk (I a) (F a j))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj,map_zero,map_zero]

theorem realize (x : B × B)
    (hx : Clearing.localized (σ n) (Cyclic.specialize a (algebraMap k B)) 0 x) :
    ∃ f : Valid a →ₐ[k] B, xy a f = x := by
  obtain ⟨hu,hz⟩ := (condition a x).mp hx
  let v : MvPolynomial (Fin 2) k →ₐ[k] B := aeval ![x.1,x.2]
  have hI : I a ≤ RingHom.ker v := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|h)
    · exact hz 0
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact hz 1
  let h : A a →ₐ[k] B := Ideal.Quotient.liftₐ (I a) v (fun _ hp => hI hp)
  have hh : IsUnit (h (nd a)) := hu
  let f : Valid a →ₐ[k] B := IsLocalization.Away.liftAlgHom (nd a) hh
  have eq (p : MvPolynomial (Fin 2) k) : f (π a p) = v p := by
    exact IsLocalization.Away.lift_eq (S := Valid a) (nd a)
      (g := h.toRingHom) hh (Ideal.Quotient.mk (I a) p)
  refine ⟨f,?_⟩
  unfold xy coord
  rw [eq,eq]
  simp [v]

def points (B : Type) [CommRing B] [Algebra k B] [Algebra ℚ B] :
    (Valid a →ₐ[k] B) ≃ {x : B × B // Clearing.localized (σ n)
      (Cyclic.specialize a (algebraMap k B)) 0 x} :=
  Equiv.ofBijective (fun f => ⟨xy a f,solution a f⟩)
    ⟨fun _ _ he => ext_points a (congrArg Subtype.val he), by
      rintro ⟨x,hx⟩
      obtain ⟨f,hf⟩ := realize a x hx
      exact ⟨f,Subtype.ext hf⟩⟩

theorem natural {C : Type} [CommRing C] [Algebra k C] [Algebra ℚ C]
    (g : B →ₐ[k] C) (f : Valid a →ₐ[k] B) :
    (points a C (g.comp f)).1 = (g (points a B f).1.1, g (points a B f).1.2) := rfl

end RoundTwo.ValidPoints
