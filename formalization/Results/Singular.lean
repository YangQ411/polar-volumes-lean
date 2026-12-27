import Results.TangentCharacter
import Results.Lift
import Results.FiniteGeneration

namespace PolarVolumes.Toric
variable {A : Type} [AddCancelCommMonoid A]

theorem singular {I : Ideal (AddMonoidAlgebra ℂ A)} [I.IsPrime] (h : Obstruction I) :
    ¬ Algebra.IsSmoothAt ℂ I := by
  obtain ⟨F,m,p,q,hI,hm,hp,hq,hr⟩ := h
  exact cubic_obstruction I F hI m p q hm hp hq hr

theorem locus (a : PrimeSpectrum (AddMonoidAlgebra ℂ A))
    (he : (puncturedSpectrum A)ᶜ = {a}) (hs : Obstruction a.asIdeal)
    (hp : puncturedSpectrum A ⊆ Algebra.smoothLocus ℂ (AddMonoidAlgebra ℂ A)) :
    (Algebra.smoothLocus ℂ (AddMonoidAlgebra ℂ A))ᶜ = {a} := by
  refine Set.Subset.antisymm ((Set.compl_subset_compl.mpr hp).trans he.le) ?_
  rintro b (rfl : b = a)
  exact singular hs

theorem singularP :
    (Algebra.smoothLocus ℂ (AddMonoidAlgebra ℂ (lattice PentagonToric.ray)))ᶜ = {pentagonApex} :=
  locus _ pentagon_apex obstructionP affineP.1.2

theorem singularH :
    (Algebra.smoothLocus ℂ (AddMonoidAlgebra ℂ (lattice HexagonToric.ray)))ᶜ = {hexagonApex} :=
  locus _ hexagon_apex obstructionH affineH.1.2

end PolarVolumes.Toric
