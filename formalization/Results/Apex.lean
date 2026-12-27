import Results.FaceMonoid
import Results.AwaySmooth

noncomputable section
namespace PolarVolumes.Toric
open AddMonoidAlgebra
open PentagonToric (Vec det)

/-- Three unimodular rays suffice to rule out nonzero invertible exponents. -/
theorem lattice_positive {ι : Type} (v : ι → Vec) (i j k : ι)
    (hd : det (v i) (v j) (v k) = 1) (a b : lattice v) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hz (l : ι) : ev (v l) a.val = 0 := by
    have hn : a.val + b.val = 0 := congrArg Subtype.val h
    have e : ev (v l) (a.val + b.val) = 0 := by rw [hn]; simp [ev]
    rw [ev_add] at e
    have ha := a.property l
    have hb := b.property l
    omega
  have ha : a = 0 := by
    apply Subtype.ext
    rw [← reconstruct _ _ _ hd a.val,hz,hz,hz]
    simp [expand]
  rw [ha,zero_add] at h
  exact ⟨ha,h⟩

variable {A : Type} [AddCancelCommMonoid A]
  (hp : ∀ a b : A, a+b = 0 → a = 0 ∧ b = 0)

def apexCharacter (h : ∀ a b : A, a+b = 0 → a = 0 ∧ b = 0) :
    Multiplicative A →* ℂ := by
  classical
  refine ⟨⟨fun x => if x.toAdd = 0 then 1 else 0,by simp⟩,?_⟩
  intro a b
  have e : a.toAdd + b.toAdd = 0 ↔ a.toAdd = 0 ∧ b.toAdd = 0 :=
    ⟨h _ _,fun ⟨ha,hb⟩ => by rw [ha,hb,zero_add]⟩
  by_cases ha : a.toAdd = 0 <;> by_cases hb : b.toAdd = 0 <;>
    simp [e,ha,hb]

def apexEvaluation (h : ∀ a b : A, a+b = 0 → a = 0 ∧ b = 0) :
    AddMonoidAlgebra ℂ A →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ A (apexCharacter h)

theorem apex_single (a : A) [Decidable (a = 0)] (c : ℂ) :
    apexEvaluation hp (single a c) = if a = 0 then c else 0 := by
  classical
  rw [apexEvaluation,lift_single]
  by_cases h : a = 0 <;> simp [apexCharacter,h]

theorem apex_constant (x : AddMonoidAlgebra ℂ A) :
    apexEvaluation hp x = x.coeff 0 := by
  classical
  induction x using AddMonoidAlgebra.induction_on with
  | of a =>
    change apexEvaluation hp (single a 1) = (single a (1 : ℂ)).coeff 0
    rw [apex_single,coeff_single,Finsupp.single_apply]
  | add x y hx hy => rw [map_add,hx,hy,coeff_add,Finsupp.add_apply]
  | smul c x hx => rw [map_smul,hx,coeff_smul,Finsupp.smul_apply]

theorem apex_surjective : Function.Surjective (apexEvaluation hp) := by
  intro z
  exact ⟨algebraMap ℂ _ z,(apexEvaluation hp).commutes z⟩

theorem apex_maximal : (RingHom.ker (apexEvaluation hp)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (apex_surjective hp)

def monomialApex (h : ∀ a b : A, a+b = 0 → a = 0 ∧ b = 0) :
    PrimeSpectrum (AddMonoidAlgebra ℂ A) :=
  ⟨RingHom.ker (apexEvaluation h),(apex_maximal h).isPrime⟩

theorem apex_closed : IsClosed ({monomialApex hp} : Set (PrimeSpectrum (AddMonoidAlgebra ℂ A))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (apex_maximal hp)

theorem apex_ker_le (I : Ideal (AddMonoidAlgebra ℂ A))
    (hi : ∀ a : A, a ≠ 0 → single a (1 : ℂ) ∈ I) :
    (monomialApex hp).asIdeal ≤ I := by
  classical
  have red (x : AddMonoidAlgebra ℂ A) :
      x - algebraMap ℂ (AddMonoidAlgebra ℂ A) (apexEvaluation hp x) ∈ I := by
    induction x using AddMonoidAlgebra.induction_on with
    | of a =>
      change single a (1 : ℂ) - algebraMap ℂ _ (apexEvaluation hp (single a 1)) ∈ I
      rw [apex_single]
      by_cases h : a = 0
      · subst a
        rw [ite_eq_left rfl,map_one]
        exact sub_self (1 : AddMonoidAlgebra ℂ A) ▸ I.zero_mem
      · rw [ite_eq_right h,map_zero,sub_zero]
        exact hi a h
    | add x y hx hy =>
      rw [map_add,map_add,add_sub_add_comm]
      exact I.add_mem hx hy
    | smul c x hx =>
      rw [map_smul,smul_eq_mul,map_mul,← Algebra.smul_def,← smul_sub]
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ hx
  intro x hx
  change apexEvaluation hp x = 0 at hx
  simpa only [hx,map_zero,sub_zero] using red x

theorem apex_complement :
    (puncturedSpectrum A)ᶜ = {monomialApex hp} := by
  classical
  ext P
  rw [Set.mem_compl_iff,Set.mem_singleton_iff]
  constructor
  · intro h
    apply PrimeSpectrum.ext
    exact ((apex_maximal hp).eq_of_le P.isPrime.ne_top
      (apex_ker_le hp P.asIdeal (fun a ha => by
        by_contra hm
        exact h ⟨a,ha,hm⟩))).symm
  · rintro rfl ⟨a,ha,hn⟩
    apply hn
    change apexEvaluation hp (single a (1 : ℂ)) = 0
    rw [apex_single,ite_eq_right ha]

def pentagonApex : PrimeSpectrum (AddMonoidAlgebra ℂ (lattice PentagonToric.ray)) :=
  monomialApex (lattice_positive _ _ _ _ PentagonToric.full_basis_det)

def hexagonApex : PrimeSpectrum (AddMonoidAlgebra ℂ (lattice HexagonToric.ray)) :=
  monomialApex (lattice_positive _ _ _ _ HexagonToric.full_basis_det)

theorem pentagon_apex : (puncturedSpectrum (lattice PentagonToric.ray))ᶜ = {pentagonApex} :=
  apex_complement _

theorem hexagon_apex : (puncturedSpectrum (lattice HexagonToric.ray))ᶜ = {hexagonApex} :=
  apex_complement _

end PolarVolumes.Toric
end
