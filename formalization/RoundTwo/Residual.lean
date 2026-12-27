import RoundTwo.Rank
import RoundTwo.JetsInterpolation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Residual dimension after interpolation

The generators must actually vanish under the algebra maps. The abstract
descent does not assume coprimality or homogeneity. Those conditions enter
only in the dimension computation.
-/

noncomputable section

namespace RoundTwo.Residual

open MvPolynomial Rank

variable {K : Type*} [Field K] {P : Type*}
variable {A : P → Type*} [∀ p, CommRing (A p)] [∀ p, Algebra K (A p)]
variable (e : ∀ p, MvPolynomial (Fin 3) K →ₐ[K] A p)
variable {G H D N Z : MvPolynomial (Fin 3) K} {d k n B : ℕ}

/-- Combined local map before taking the quotient. -/
def combined (k : ℕ) : S K k →ₗ[K] (∀ p, A p) :=
  LinearMap.pi fun p =>
    (e p).toLinearMap.domRestrict (homogeneousSubmodule (Fin 3) K k)

theorem multiples_le_ker (d k : ℕ) (h : ∀ p, e p G = 0) :
    multiples G d k ≤ LinearMap.ker (combined e k) := by
  rintro x ⟨y, hy⟩
  rw [LinearMap.mem_ker]
  funext p
  change e p x.val = 0
  rw [← hy, map_mul, h, zero_mul]

theorem relations_le_ker (d k : ℕ) (g : ∀ p, e p G = 0) (h : ∀ p, e p H = 0) :
    relations G H d k ≤ LinearMap.ker (combined e k) :=
  sup_le (multiples_le_ker e d k g) (multiples_le_ker e d k h)

/-- The induced combined map on the homogeneous quotient. -/
def descended (d k : ℕ) (g : ∀ p, e p G = 0) (h : ∀ p, e p H = 0) :
    Q G H d k →ₗ[K] (∀ p, A p) :=
  (relations G H d k).liftQ (combined e k) (relations_le_ker e d k g h)

variable (g : ∀ p, e p G = 0) (h : ∀ p, e p H = 0)

theorem descended_mk (d k : ℕ) (x : S K k) :
    descended e d k g h ((relations G H d k).mkQ x) = combined e k x := rfl

theorem descended_surjective (d : ℕ) (hs : Function.Surjective (combined e k)) :
    Function.Surjective (descended e d k g h) := by
  intro z
  obtain ⟨x, hx⟩ := hs z
  exact ⟨(relations G H d k).mkQ x, (descended_mk e g h d k x).trans hx⟩

theorem class_mem_ker_of_dvd (d : ℕ) (hD : ∀ p, e p D = 0) {x : S K k} (hx : D ∣ x.val) :
    (relations G H d k).mkQ x ∈ LinearMap.ker (descended e d k g h) := by
  rw [LinearMap.mem_ker, descended_mk]
  funext p
  change e p x.val = 0
  obtain ⟨y, hy⟩ := hx
  rw [hy, map_mul, hD, zero_mul]

section Dimension

variable [Fintype P] [∀ p, FiniteDimensional K (A p)]

/-- This additive equality also bounds the total target dimension by `d²`. -/
theorem rank_nullity (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hG0 : G ≠ 0) (hH0 : H ≠ 0) (hc : IsRelPrime G H) (hd : 0 < d)
    (hk : 2*d ≤ k) (hs : Function.Surjective (combined e k)) :
    (∑ p, Module.finrank K (A p)) +
      Module.finrank K (LinearMap.ker (descended e d k g h)) = d^2 := by
  have hr := (descended e d k g h).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (descended_surjective e g h d hs),
    finrank_top, Module.finrank_pi_fintype, finrank_Q hG hH hG0 hH0 hc hd hk] at hr
  exact hr

theorem residual_dimension (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hG0 : G ≠ 0) (hH0 : H ≠ 0) (hc : IsRelPrime G H) (hd : 0 < d)
    (hk : 2*d ≤ k) (hs : Function.Surjective (combined e k)) :
    Module.finrank K (LinearMap.ker (descended e d k g h)) =
      d^2 - ∑ p, Module.finrank K (A p) := by
  have hr := rank_nullity e g h hG hH hG0 hH0 hc hd hk hs
  omega

end Dimension

/-- A family one larger than the kernel rank bound has a nontrivial
linear combination in the space of relations. -/
theorem kernel_relation (f : Fin (B+1) → S K k)
    (hf : ∀ j, (relations G H d k).mkQ (f j) ∈ LinearMap.ker (descended e d k g h))
    (hb : Module.finrank K (LinearMap.ker (descended e d k g h)) ≤ B) :
    ∃ c : Fin (B+1) → K, (∃ j, c j ≠ 0) ∧ (∑ j, c j • f j) ∈ relations G H d k := by
  let u : Fin (B+1) → LinearMap.ker (descended e d k g h) :=
    fun j => ⟨(relations G H d k).mkQ (f j), hf j⟩
  have hn : ¬ LinearIndependent K u := by
    intro hi
    have hi' := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at hi'
    omega
  obtain ⟨c, hc, hnz⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c, hnz, ?_⟩
  have eq := congrArg (LinearMap.ker (descended e d k g h)).subtype hc
  rw [map_sum, map_zero] at eq
  simp only [map_smul] at eq
  rw [← Submodule.Quotient.mk_eq_zero]
  change (relations G H d k).mkQ (∑ j, c j • f j) = 0
  rw [map_sum]
  simp only [map_smul]
  exact eq

/-- The cleared scalar powers, with `j` restricted to the full range from
zero through `B`. The extra two denominator factors are deliberate. -/
def cleared (Z D N : MvPolynomial (Fin 3) K) (n k : ℕ) (j : Fin (B+1)) :=
  Z ^ (k - n*(B+2)) * D ^ (B+2-j.val) * (Z^3 * N) ^ j.val

theorem square_dvd_cleared (Z D N : MvPolynomial (Fin 3) K) (n k : ℕ) (j : Fin (B+1)) :
    D^2 ∣ cleared Z D N n k j := by
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow D (by omega)) _) _

theorem cleared_degree (hn : 3 ≤ n) (hk : n*(B+2) ≤ k)
    (hZ : Z.IsHomogeneous 1) (hD : D.IsHomogeneous n) (hN : N.IsHomogeneous (n-3))
    (j : Fin (B+1)) : (cleared Z D N n k j).IsHomogeneous k := by
  have hp : (Z^3 * N).IsHomogeneous n := by
    have he := (hZ.pow 3).mul hN
    rwa [show 1 * 3 + (n-3) = n by omega] at he
  have he := ((hZ.pow (k - n*(B+2))).mul (hD.pow (B+2-j.val))).mul (hp.pow j.val)
  rw [one_mul, add_assoc, ← Nat.mul_add, show B+2-j.val+j.val = B+2 by omega,
    Nat.sub_add_cancel hk] at he
  exact he

section Crossings

open Jets

variable {I : Type*} [DecidableEq I] [Fintype I] [Fintype P]
variable {L : I → Form K} (s : Selection I P)
variable (charts : ∀ p, Chart (L (s.i p)) (L (s.j p))) (full : P → Bool)

abbrev atCrossings (p : P) : Form K →ₐ[K] Target K (full p) :=
  localMap (charts p) (full p)

variable (g₀ : ∀ p, atCrossings s charts full p G = 0)
variable (h₀ : ∀ p, atCrossings s charts full p H = 0)

/-- The quotient map is onto, and all target dimensions are accounted for.
No assumption of simultaneous surjectivity is made here. -/
theorem crossing_rank (hL : ∀ i, (L i).IsHomogeneous 1) (hn : NoTriple L)
    (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hG0 : G ≠ 0) (hH0 : H ≠ 0) (hc : IsRelPrime G H) (hd : 0 < d)
    (hk : 2*d ≤ k) (hi : 2 * Fintype.card I - 2 ≤ k) :
    Function.Surjective (descended (atCrossings s charts full) d k g₀ h₀) ∧
    (∑ p, if full p then 4 else 1) +
      Module.finrank K (LinearMap.ker (descended (atCrossings s charts full) d k g₀ h₀)) = d^2 := by
  have hs : Function.Surjective (combined (atCrossings s charts full) k) :=
    simultaneous s charts full hL hn hi
  refine ⟨descended_surjective _ g₀ h₀ d hs, ?_⟩
  have hr := rank_nullity _ g₀ h₀ hG hH hG0 hH0 hc hd hk hs
  simpa only [target_finrank] using hr

theorem crossing_dimension (hL : ∀ i, (L i).IsHomogeneous 1) (hn : NoTriple L)
    (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hG0 : G ≠ 0) (hH0 : H ≠ 0) (hc : IsRelPrime G H) (hd : 0 < d)
    (hk : 2*d ≤ k) (hi : 2 * Fintype.card I - 2 ≤ k) :
    Module.finrank K (LinearMap.ker (descended (atCrossings s charts full) d k g₀ h₀)) =
      d^2 - ∑ p, if full p then 4 else 1 := by
  have hr := (crossing_rank s charts full g₀ h₀ hL hn hG hH hG0 hH0 hc hd hk hi).2
  omega

omit [Fintype P] in
theorem crossing_class_mem_ker (d : ℕ) {x : S K k} (hx : (∏ r, L r)^2 ∣ x.val) :
    (relations G H d k).mkQ x ∈ LinearMap.ker (descended (atCrossings s charts full) d k g₀ h₀) :=
  class_mem_ker_of_dvd _ g₀ h₀ d (denominator_sq s charts full) hx

include g₀ h₀ in
/-- A conditional relation for the later scalar argument. The budget, vanishing
and relative primality must all be supplied by the application. -/
theorem cleared_relation (hL : ∀ i, (L i).IsHomogeneous 1) (hn : NoTriple L)
    (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hG0 : G ≠ 0) (hH0 : H ≠ 0) (hc : IsRelPrime G H) (hd : 0 < d)
    (hk : 2*d ≤ k) (hi : 2 * Fintype.card I - 2 ≤ k)
    (ht : 3 ≤ Fintype.card I) (hp : Fintype.card I * (B+2) ≤ k)
    (hZ : Z.IsHomogeneous 1) (hN : N.IsHomogeneous (Fintype.card I - 3))
    (budget : d^2 - (∑ p, if full p then 4 else 1) ≤ B) :
    ∃ c : Fin (B+1) → K, (∃ j, c j ≠ 0) ∧ ∃ y z : S K (k-d),
      (∑ j, c j • cleared Z (∏ r, L r) N (Fintype.card I) k j) = G * y.val + H * z.val := by
  have hD : (∏ r, L r).IsHomogeneous (Fintype.card I) := by
    simpa using IsHomogeneous.prod Finset.univ L (fun _ => 1) (fun i _ => hL i)
  let f : Fin (B+1) → S K k := fun j => ⟨_, cleared_degree ht hp hZ hD hN j⟩
  have hf : ∀ j, (relations G H d k).mkQ (f j) ∈
      LinearMap.ker (descended (atCrossings s charts full) d k g₀ h₀) :=
    fun j => crossing_class_mem_ker s charts full g₀ h₀ d
      (square_dvd_cleared Z (∏ r, L r) N (Fintype.card I) k j)
  have hdim := crossing_dimension s charts full g₀ h₀ hL hn hG hH hG0 hH0 hc hd hk hi
  obtain ⟨c, hc', hmem⟩ := kernel_relation _ g₀ h₀ f hf (hdim.trans_le budget)
  obtain ⟨a, ⟨y, hy⟩, b, ⟨z, hz⟩, hab⟩ := Submodule.mem_sup.mp hmem
  refine ⟨c, hc', y, z, ?_⟩
  have he := congrArg (homogeneousSubmodule (Fin 3) K k).subtype hab.symm
  rw [map_sum, map_add] at he
  simp only [map_smul] at he
  rw [hy, hz]
  exact he

end Crossings

end RoundTwo.Residual
