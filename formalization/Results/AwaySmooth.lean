import Mathlib.RingTheory.Smooth.Locus
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace PolarVolumes.Toric
open PrimeSpectrum

/-- Smoothness on a basic open implies the local criterion at every prime
of that open. The ambient algebra need not be assumed finitely presented. -/
theorem smoothAtOfAway {S : Type} [CommRing S] [Algebra ℂ S] (f : S)
    (hf : Algebra.Smooth ℂ (Localization.Away f))
    (I : Ideal S) [I.IsPrime] (hi : f ∉ I) : Algebra.IsSmoothAt ℂ I := by
  let A := Localization.Away f
  have hmem : (⟨I,inferInstance⟩ : PrimeSpectrum S) ∈
      Set.range (PrimeSpectrum.comap (algebraMap S A)) := by
    rw [PrimeSpectrum.localization_away_comap_range A f]
    exact hi
  obtain ⟨P,hP⟩ := hmem
  change (⟨I,inferInstance⟩ : PrimeSpectrum S) ∈ Algebra.smoothLocus ℂ S
  rw [← hP,← Set.mem_preimage,Algebra.smoothLocus_comap_of_isLocalization f,
    Algebra.smoothLocus_eq_univ]
  trivial

variable {A ι : Type} [AddCancelCommMonoid A]

def puncturedSpectrum (A : Type) [AddCancelCommMonoid A] :
    Set (PrimeSpectrum (AddMonoidAlgebra ℂ A)) :=
  {P | ∃ a : A, a ≠ 0 ∧ AddMonoidAlgebra.single a (1 : ℂ) ∉ P.asIdeal}

variable (w : ι → A)
  (hc : ∀ a : A, a ≠ 0 → ∃ (i : ι) (n : ℕ) (b : A), n • a = w i + b)

include hc in
theorem chart_at_prime (I : Ideal (AddMonoidAlgebra ℂ A)) [I.IsPrime]
    (hi : ∃ a : A, a ≠ 0 ∧ AddMonoidAlgebra.single a (1 : ℂ) ∉ I) :
    ∃ i, AddMonoidAlgebra.single (w i) (1 : ℂ) ∉ I := by
  obtain ⟨a,ha,h⟩ := hi
  obtain ⟨i,n,b,he⟩ := hc a ha
  refine ⟨i,fun hw => h ?_⟩
  apply (show I.IsPrime from inferInstance).mem_of_pow_mem n
  rw [AddMonoidAlgebra.single_pow,one_pow,he]
  simpa only [AddMonoidAlgebra.single_mul_single,one_mul] using
    I.mul_mem_right (AddMonoidAlgebra.single b (1 : ℂ)) hw

include hc in
theorem punctured_cover :
    puncturedSpectrum A ⊆ ⋃ i, (basicOpen (AddMonoidAlgebra.single (w i) (1 : ℂ)) :
      Set (PrimeSpectrum (AddMonoidAlgebra ℂ A))) := by
  intro P hP
  obtain ⟨i,hi⟩ := chart_at_prime w hc P.asIdeal hP
  exact Set.mem_iUnion.mpr ⟨i,hi⟩

include hc in
theorem punctured_cover_eq (hw : ∀ i, w i ≠ 0) :
    puncturedSpectrum A = ⋃ i, (basicOpen (AddMonoidAlgebra.single (w i) (1 : ℂ)) :
      Set (PrimeSpectrum (AddMonoidAlgebra ℂ A))) := by
  apply Set.Subset.antisymm (punctured_cover w hc)
  intro P hP
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hP
  exact ⟨w i,hw i,hi⟩

variable (hs : ∀ i, Algebra.Smooth ℂ (Localization.Away (AddMonoidAlgebra.single (w i) (1 : ℂ))))

include hc hs in
theorem smooth_away_from_vertex (I : Ideal (AddMonoidAlgebra ℂ A)) [I.IsPrime]
    (hi : ∃ a : A, a ≠ 0 ∧ AddMonoidAlgebra.single a (1 : ℂ) ∉ I) :
    (∃ i, AddMonoidAlgebra.single (w i) (1 : ℂ) ∉ I ∧
      Algebra.Smooth ℂ (Localization.Away (AddMonoidAlgebra.single (w i) (1 : ℂ)))) ∧
    Algebra.IsSmoothAt ℂ I := by
  obtain ⟨i,hi⟩ := chart_at_prime w hc I hi
  exact ⟨⟨i,hi,hs i⟩,smoothAtOfAway _ (hs i) I hi⟩

include hc hs in
theorem punctured_smooth :
    puncturedSpectrum A ⊆ Algebra.smoothLocus ℂ (AddMonoidAlgebra ℂ A) :=
  fun P hP => (smooth_away_from_vertex w hc hs P.asIdeal hP).2

end PolarVolumes.Toric
end
