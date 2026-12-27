import RoundTwo.Fiber

noncomputable section
namespace RoundTwo.EField
open Gen PolarVolumes.Incidence

abbrev Ω (n : ℕ) := AlgebraicClosure (K n)
def geoRows (n : ℕ) := Cyclic.specialize (rows n) (algebraMap (K n) (Ω n))
abbrev Point (n : ℕ) := {z : Ω n × Ω n // Clearing.localized (σ n) (geoRows n) 0 z}
def value (n : ℕ) (z : Point n) := Clearing.value (σ n) (geoRows n) 0 z.val

/- Send the generic coordinates along each embedding. Naturality identifies
the image value. R6c supplies the size of the entire valid geometric fiber
so the injection exhausts it. -/
set_option maxHeartbeats 1200000 in
theorem points (n : ℕ) {E : Type} [Field E] [CharZero E] [Algebra (K n) E]
    (a : Index n → E × E) (x : E × E) (f : E)
    (ha : Cyclic.specialize (rows n) (algebraMap (K n) E) = a)
    (hl : Clearing.localized (σ n) a 0 x)
    (hf : Clearing.value (σ n) a 0 x = f)
    (hinj : Function.Injective (fun φ : E →ₐ[K n] Ω n => φ f))
    (hc : Nat.card (E →ₐ[K n] Ω n) = budget (n+3)) :
    (∃ e : (E →ₐ[K n] Ω n) ≃ Point n, ∀ φ,
      (e φ).val = (φ x.1, φ x.2) ∧ value n (e φ) = φ f) ∧
    Function.Injective (value n) ∧
    Set.range (value n) = Set.range (fun φ : E →ₐ[K n] Ω n => φ f) := by
  have aux (φ : E →ₐ[K n] Ω n) :
      Clearing.localized (σ n) (geoRows n) 0 (φ x.1,φ x.2) ∧
      Clearing.value (σ n) (geoRows n) 0 (φ x.1,φ x.2) = φ f := by
    let j := φ.toRingHom.toRatAlgHom
    have hr : mapPair j ∘ a = geoRows n := by
      rw [← ha]
      funext i
      exact Prod.ext (φ.commutes (rows n i).1) (φ.commutes (rows n i).2)
    have h₁ := Clearing.map_localized (σ n) a 0 x j (Cyclic.rotate_ne n) hl
    have h₂ := Clearing.value_natural (σ n) a 0 x j (Cyclic.rotate_ne n) hl
    rw [hr] at h₁
    rw [hf,hr] at h₂
    exact ⟨h₁,h₂.symm⟩
  let p : (E →ₐ[K n] Ω n) → Point n := fun φ => ⟨(φ x.1,φ x.2),(aux φ).1⟩
  have ev (φ) : value n (p φ) = φ f := (aux φ).2
  have inj : Function.Injective p := fun φ ψ h =>
    hinj ((ev φ).symm.trans ((congrArg (value n) h).trans (ev ψ)))
  obtain ⟨u⟩ := (Fiber.R6c_REDUCED n).1.2.2
  let _ : Finite (Point n) := Finite.of_equiv _ u
  have hp : Function.Bijective p := by
    apply (Nat.bijective_iff_injective_and_card p).mpr
    exact ⟨inj, hc.trans ((Nat.card_fin _).symm.trans (Nat.card_congr u))⟩
  refine ⟨⟨Equiv.ofBijective p hp, fun φ => ⟨rfl,ev φ⟩⟩,?_,?_⟩
  · intro y z h
    obtain ⟨φ,rfl⟩ := hp.2 y
    obtain ⟨ψ,rfl⟩ := hp.2 z
    exact congrArg p (hinj ((ev φ).symm.trans (h.trans (ev ψ))))
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨φ,rfl⟩ := hp.2 z
      exact ⟨φ,(ev φ).symm⟩
    · rintro ⟨φ,rfl⟩
      exact ⟨p φ,ev φ⟩

end RoundTwo.EField
