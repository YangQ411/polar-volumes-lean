import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section
namespace PolarVolumes
open AddMonoidAlgebra

variable (R : Type) [CommRing R] {A B : Type} [AddCancelCommMonoid A] [AddCancelCommMonoid B]
    (f : A →+ B) (hf : Function.Injective f) (w : A) (hu : IsAddUnit (f w))
    (hs : ∀ b : B, ∃ n : ℕ, ∃ a : A, f a = b + n • (f w))

include hf hu hs in
theorem monomialIsLocalization :
    letI := (AddMonoidAlgebra.mapDomainAlgHom R R f).toRingHom.toAlgebra
    IsLocalization.Away (single w (1:R)) (AddMonoidAlgebra R B) := by
  let g := AddMonoidAlgebra.mapDomainAlgHom R R f
  let _ := g.toRingHom.toAlgebra
  let t := single w (1:R)
  have h (a : A) (c : R) : g (single a c) = single (f a) c :=
    AddMonoidAlgebra.mapDomain_single
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · obtain ⟨b,hb⟩ := hu.exists_neg
    change IsUnit (g (single w (1:R)))
    rw [h]
    apply isUnit_iff_exists_inv.mpr
    exact ⟨single b 1,by rw [single_mul_single,hb,one_mul]; rfl⟩
  · intro y
    change ∃ n : ℕ, ∃ a : AddMonoidAlgebra R A, y * g t ^ n = g a
    induction y using AddMonoidAlgebra.induction_on with
    | of b =>
      obtain ⟨n,a,ha⟩ := hs b
      refine ⟨n,single a 1,?_⟩
      change single b 1 * g (single w (1:R)) ^ n = _
      rw [h,h,single_pow,one_pow,single_mul_single,ha,one_mul]
    | add x y hx hy =>
      obtain ⟨n,a,ha⟩ := hx
      obtain ⟨m,b,hb⟩ := hy
      refine ⟨n+m,a*t^m+b*t^n,?_⟩
      rw [map_add,map_mul,map_mul,map_pow,map_pow,← ha,← hb,add_mul,pow_add]
      simp only [mul_assoc,mul_comm,mul_left_comm]
    | smul c x hx =>
      obtain ⟨n,a,ha⟩ := hx
      exact ⟨n,c • a,by rw [smul_mul_assoc,ha,map_smul]⟩
  · intro a b e
    have hginj : Function.Injective g := AddMonoidAlgebra.mapDomain_injective hf
    exact ⟨0,congrArg (_ * ·) (hginj e)⟩

/-- Inverting a single monomial realizes the enlarged exponent monoid. -/
def monomialLocalization (R : Type) [CommRing R] {A B : Type}
    [AddCancelCommMonoid A] [AddCancelCommMonoid B] (f : A →+ B)
    (hf : Function.Injective f) (w : A) (hu : IsAddUnit (f w))
    (hs : ∀ b : B, ∃ n : ℕ, ∃ a : A, f a = b + n • (f w)) :
    Localization.Away (single w (1:R)) ≃ₐ[R] AddMonoidAlgebra R B := by
  let g := AddMonoidAlgebra.mapDomainAlgHom R R f
  let _ := g.toRingHom.toAlgebra
  let _ : IsScalarTower R (AddMonoidAlgebra R A) (AddMonoidAlgebra R B) :=
    IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  let _ := monomialIsLocalization R f hf w hu hs
  exact (IsLocalization.algEquiv (Submonoid.powers (single w (1:R)))
    (Localization.Away (single w (1:R))) (AddMonoidAlgebra R B)).restrictScalars R

include hf hu hs in
theorem monomialLocalization_single (a : A) (c : R) :
    monomialLocalization R f hf w hu hs
      (algebraMap (AddMonoidAlgebra R A) _ (single a c)) = single (f a) c := by
  let g := AddMonoidAlgebra.mapDomainAlgHom R R f
  let _ := g.toRingHom.toAlgebra
  let _ := monomialIsLocalization R f hf w hu hs
  have h := (IsLocalization.algEquiv (Submonoid.powers (single w (1:R)))
    (Localization.Away (single w (1:R))) (AddMonoidAlgebra R B)).commutes (single a c)
  exact h.trans (show g (single a c) = single (f a) c from AddMonoidAlgebra.mapDomain_single)

end PolarVolumes
