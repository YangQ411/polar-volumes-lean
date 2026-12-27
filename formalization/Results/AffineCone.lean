import Results.FaceMonoid
import Results.MonomialLocalization
import Results.SmoothLaurent
import Results.AwaySmooth

noncomputable section
namespace PolarVolumes.Toric
open PrimeSpectrum AddMonoidAlgebra
open PentagonToric (Vec)

def Charts (ι A : Type) [AddCancelCommMonoid A] : Prop :=
  (∃ w : ι → A, (∀ i, w i ≠ 0) ∧
    puncturedSpectrum A = ⋃ i, (basicOpen (single (w i) (1:ℂ)) :
      Set (PrimeSpectrum (AddMonoidAlgebra ℂ A))) ∧
    (∀ i, Nonempty (Localization.Away (single (w i) (1:ℂ)) ≃ₐ[ℂ] AddMonoidAlgebra ℂ Std))) ∧
  puncturedSpectrum A ⊆ Algebra.smoothLocus ℂ (AddMonoidAlgebra ℂ A)

theorem smooth_of_cover {ι A : Type} [AddCancelCommMonoid A]
    (h : StandardCover (ι := ι) A) : Charts ι A := by
  obtain ⟨w,hf,hc⟩ := h
  have hw (i : ι) : w i ≠ 0 := by
    intro he
    obtain ⟨f,_,e,_⟩ := hf i
    rw [he,map_zero] at e
    exact (by decide : (0 : Std) ≠ (0,0,1)) e
  have he (i : ι) : Nonempty
      (Localization.Away (single (w i) (1:ℂ)) ≃ₐ[ℂ] AddMonoidAlgebra ℂ Std) := by
    obtain ⟨f,hi,e,hs⟩ := hf i
    have hu : IsAddUnit (f (w i)) := by
      rw [e]
      exact ⟨⟨(0,0,1),(0,0,-1),by decide,by decide⟩,rfl⟩
    exact ⟨monomialLocalization ℂ f hi (w i) hu hs⟩
  have hs (i : ι) : Algebra.Smooth ℂ (Localization.Away (single (w i) (1:ℂ))) := by
    let _ := smoothProperFaceChart
    exact Algebra.Smooth.of_equiv (he i).some.symm
  exact ⟨⟨w,hw,punctured_cover_eq w hc hw,he⟩,punctured_smooth w hc hs⟩

def AffineCone {ι : Type} (v : ι → Vec) : Prop :=
  Charts ι (lattice v) ∧
    ∀ m : Vec, (∀ i, 0 < ev (v i) m) ↔ ∃ a : lattice v, m = (0,0,1) + a.val

theorem affineP : AffineCone PentagonToric.ray :=
  ⟨smooth_of_cover coverP,strict_lattice _ PentagonToric.height_one⟩

theorem affineH : AffineCone HexagonToric.ray :=
  ⟨smooth_of_cover coverH,strict_lattice _ HexagonToric.height_one⟩

end PolarVolumes.Toric
