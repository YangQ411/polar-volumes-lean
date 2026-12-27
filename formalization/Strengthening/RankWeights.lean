import Strengthening.RankBase
import Strengthening.RankOrbit

/-! Fourier characters in the fixed effective lattice and in the integral fan presentation. -/
noncomputable section
namespace Strengthening
open P2B P3A Extremal Toric
open PolarVolumes.Analytic.LinkIntegral PolarVolumes.GeneralRank
open PolarVolumes.PentagonToric (Vec)
open UnitAddTorus
open scoped Real Matrix
set_option maxHeartbeats 3000000

/-- In the radians convention this is exp(i t ⟨b,m⟩). -/
theorem fourier_reeb (b : E 3) (m : Z 3) (t : ℝ) :
    mFourier m (radians (t • b)) =
      Complex.exp (Complex.I * t * (weight b m : ℂ)) := by
  rw [time_change,PolarVolumes.Flow.char_flow]
  have e : (∑ i, (m i : ℝ)*b i) = weight b m :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem regular_pos {k : ℕ} {b : E 3} {v : ℝ} {C : Set P6.Dual}
    (hc : Competitor k b v C) (m : Z 3) (hm : regular C m) (hne : m ≠ 0) :
    0 < weight b m := by
  apply hc.positive _ hm
  intro h
  apply hne
  have e := congrArg Geo.coords h
  rw [coords_dual] at e
  funext i
  have hi : (m i : ℝ) = 0 := congrFun e i
  exact_mod_cast hi

/-- The pairing is unchanged by simultaneous transport of vector and covector. -/
theorem weight_transport (b : E 3) (m : Z 3) (U V : Mat ℤ) (h : U*V = 1) :
    weight (Matrix.vecMul b ((Int.castRingHom ℝ).mapMatrix U)) (V.mulVec m) = weight b m := by
  let f := (Int.castRingHom ℝ).mapMatrix (m := Fin 3)
  have e : ivec (V.mulVec m) = (f V).mulVec (ivec m) := by
    funext i
    simp [ivec,Matrix.mulVec,dotProduct,f]
  have h1 : f U * f V = 1 := by rw [← map_mul,h,map_one]
  change Matrix.vecMul b (f U) ⬝ᵥ ivec (V.mulVec m) = _
  rw [e,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,h1,Matrix.vecMul_one]
  rfl


def latticeEquiv : Vec ≃+ Z 3 where
  toFun := toLattice
  invFun := fun m => (m 0,m 1,m 2)
  left_inv _ := rfl
  right_inv m := by funext i; fin_cases i <;> rfl
  map_add' u v := by funext i; fin_cases i <;> rfl

def latticeAtom (C : Set P6.Dual) (m : Z 3) : Prop :=
  m ≠ 0 ∧ regular C m ∧
    ∀ a, regular C a → ∀ b, regular C b → a + b = m → a = 0 ∨ b = 0

theorem atom_iff_lattice {k : ℕ} (s : Sharp.Param k ℤ) (m : Vec) :
    latticeAtom (characterCone (Fwd.ray s)) (toLattice m) ↔ atom s m := by
  have nz (u : Vec) : toLattice u = 0 ↔ u = 0 :=
    (map_eq_zero_iff latticeEquiv latticeEquiv.injective)
  have add (u v : Vec) : toLattice u + toLattice v = toLattice m ↔ u + v = m := by
    change latticeEquiv u + latticeEquiv v = latticeEquiv m ↔ _
    rw [← map_add,latticeEquiv.injective.eq_iff]
  unfold latticeAtom atom
  rw [ne_eq,nz,regular_iff_lattice]
  constructor
  · rintro ⟨hm,hc,h⟩
    refine ⟨hm,hc,fun u hu v hv he => ?_⟩
    exact (h _ ((regular_iff_lattice _ u).mpr hu) _
      ((regular_iff_lattice _ v).mpr hv) ((add u v).mpr he)).imp (nz u).mp (nz v).mp
  · rintro ⟨hm,hc,h⟩
    refine ⟨hm,hc,?_⟩
    intro a ha b hb he
    obtain ⟨u,rfl⟩ := latticeEquiv.surjective a
    obtain ⟨v,rfl⟩ := latticeEquiv.surjective b
    exact (h u ((regular_iff_lattice _ u).mp ha) v
      ((regular_iff_lattice _ v).mp hb) ((add u v).mp he)).imp (nz u).mpr (nz v).mpr

end Strengthening
