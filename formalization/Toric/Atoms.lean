import Fwd.Fan
import Results.Comparison
import Point.Field
import Toric.Slope

/-! Indecomposable regular characters of the original height-one fan. -/
noncomputable section
open PolarVolumes.Area IntermediateField
open PolarVolumes.PentagonToric (Vec)
open PolarVolumes.Toric (ev ev_add lattice)
open RoundTwo.Gen (Index)
open Sharp (iC iO iX point)
namespace Toric

/-- Indecomposability is relative to the full integral character monoid. -/
def atom {k : ℕ} (s : Sharp.Param k ℤ) (m : Vec) : Prop :=
  m ≠ 0 ∧ m ∈ lattice (Fwd.ray s) ∧
    ∀ a ∈ lattice (Fwd.ray s), ∀ b ∈ lattice (Fwd.ray s), a + b = m → a = 0 ∨ b = 0

def delta (z : Plane) (m : Vec) : ℝ :=
  PolarVolumes.Comparison.direction z ⬝ᵥ ![(m.1:ℝ),(m.2.1:ℝ),(m.2.2:ℝ)]

def slopeVec (t : ℕ) : Vec := (-(t:ℤ),1,t)

theorem slopeVec_injective : Function.Injective slopeVec := by
  intro a b hab
  have h : (a : ℤ) = b := congrArg (fun v : Vec => v.2.2) hab
  exact_mod_cast h

theorem slopeVec_field (z : Plane) (t : ℕ) :
    ℚ⟮delta z (slopeVec t)⟯ = ℚ⟮z 1 - t * z 0⟯ := by
  have h : delta z (slopeVec t) =
      (z 1 - t * z 0 + algebraMap ℚ ℝ t) * algebraMap ℚ ℝ 3 := by
    simp [delta, PolarVolumes.Comparison.direction, dotProduct, Fin.sum_univ_succ, slopeVec]
    ring
  rw [h, adjoin_simple_mul_algebraMap _ _ (by norm_num), adjoin_simple_add_algebraMap]

variable {k T : ℕ}

/-- Every nonzero character in the face cut out by X has positive second coordinate. -/
theorem face_positive (s : Sharp.Param k ℤ) (i : Index k)
    (hx : 1 < (point s i).1) (hy : 0 < (point s i).2)
    (a : Vec) (ha : a ∈ lattice (Fwd.ray s)) (hf : ev (Fwd.ray s (iX k)) a = 0)
    (hn : a ≠ 0) : 0 < a.2.1 := by
  have ho := ha (iO k)
  have hi := ha i
  rw [(Fwd.anchored s).2.1] at ho
  rw [(Fwd.anchored s).2.2] at hf
  simp [ev] at ho hf
  simp only [Fwd.ray, ev, one_mul] at hi
  by_contra! h
  have h₁ : a.1 ≤ 0 := by omega
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hy.le h
  have e₁ : a.1 = 0 := by
    by_contra ne
    have e := mul_neg_of_pos_of_neg (sub_pos.mpr hx) (lt_of_le_of_ne h₁ ne)
    linarith
  have e₂ : a.2.1 = 0 := by
    by_contra ne
    have e := mul_neg_of_pos_of_neg hy (lt_of_le_of_ne h ne)
    rw [e₁, mul_zero] at hi
    omega
  apply hn
  exact Prod.ext e₁ (Prod.ext e₂ (show a.2.2 = 0 by omega))

theorem slopeVec_atom (s : Sharp.Param k ℤ) (hk : 1 ≤ k)
    (ht : ∀ i : Index k, 2 < i.val → 1 < (point s i).1 ∧ (T:ℤ) * ((point s i).1 - 1) < (point s i).2)
    (t : ℕ) (hT : t ≤ T) : atom s (slopeVec t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have h : (1:ℤ) = 0 := congrArg (fun v : Vec => v.2.1) e
    omega
  · intro i
    by_cases hm : 2 < i.val
    · obtain ⟨hx,hy⟩ := ht i hm
      have h := mul_le_mul_of_nonneg_right (show (t:ℤ) ≤ T by exact_mod_cast hT)
        (sub_pos.mpr hx).le
      simp only [ev, Fwd.ray, slopeVec]
      linarith
    have h : i = iC k ∨ i = iO k ∨ i = iX k := by
      simp only [Fin.ext_iff, iC, iO, iX]
      omega
    rcases h with rfl | rfl | rfl <;>
      simp [ev, slopeVec, (Fwd.anchored s).1, (Fwd.anchored s).2.1, (Fwd.anchored s).2.2]
    omega
  · intro a ha b hb he
    have zero : ev (Fwd.ray s (iX k)) a + ev (Fwd.ray s (iX k)) b = 0 := by
      rw [← ev_add, he, (Fwd.anchored s).2.2]
      simp [ev, slopeVec]
    have haX := ha (iX k)
    have hbX := hb (iX k)
    let i : Index k := ⟨3,by omega⟩
    obtain ⟨hx,hy⟩ := ht i (by change 2 < (3 : ℕ); decide)
    have hp := lt_of_le_of_lt (mul_nonneg (Int.natCast_nonneg T) (sub_pos.mpr hx).le) hy
    by_contra! h
    have aa := face_positive s i hx hp a ha (by omega) h.1
    have bb := face_positive s i hx hp b hb (by omega) h.2
    have total : a.2.1 + b.2.1 = 1 := congrArg (fun v : Vec => v.2.1) he
    omega

/-- Arbitrarily many distinct atoms on one selected fan, each generating its point field. -/
theorem ray_atoms {k h : ℕ} (s : Sharp.Param k ℤ) (z : Plane) (hk : 1 ≤ k)
    (ht : ∀ i : Index k, 2 < i.val → 1 < (point s i).1 ∧
      (((2*k^2+k+1+h:ℕ):ℤ) * ((point s i).1 - 1) < (point s i).2))
    (hfin : FiniteDimensional ℚ (RoundFour.jointField z))
    (hd : Module.finrank ℚ (RoundFour.jointField z) = 2*k^2+k+1) :
    ∃ A : Finset Vec, A.card = h ∧ ∀ m ∈ A, atom s m ∧
      ℚ⟮delta z m⟯ = RoundFour.jointField z ∧
      Module.finrank ℚ ℚ⟮delta z m⟯ = 2*k^2+k+1 := by
  obtain ⟨S,hc,hg⟩ := goodSlopes (z 0) (z 1) _ rfl hfin _ h hd.le
  refine ⟨S.image slopeVec, (Finset.card_image_of_injective S slopeVec_injective).trans hc, ?_⟩
  intro m hm
  obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨_,hu,he⟩ := hg t ht'
  have eq := (slopeVec_field z t).trans he
  exact ⟨slopeVec_atom s hk ht t hu, eq, by rw [eq]; exact hd⟩

end Toric
