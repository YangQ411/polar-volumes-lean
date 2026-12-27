import RoundTwo.FAngle
import RoundTwo.FCVolume

/-! # Toric moment quotient, contact normalization and the regular set -/
noncomputable section
open Set MeasureTheory PolarVolumes.Area
namespace RoundTwo.FG
open FA FC
variable {L : Type} {P : Set Plane} {x : Plane}

/-- The three evaluations of the contact form on the integral generators.
The last equation says that the form takes value one on the Reeb field. -/
structure Contact (L : Type) (x : Plane) where
  eta : L → Moment
  unit : ∀ p, 3 * height x (eta p) = 1

def Contact.mom (a : Contact L x) (p : ℝ × L) : Moment := (p.1^2 / 2) • a.eta p.2

theorem hamiltonian (a : Contact L x) (p : ℝ × L) :
    3 * height x (a.mom p) = p.1^2 / 2 := by
  have h := a.unit p.2
  simp only [Contact.mom, height, dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul] at h ⊢
  linear_combination p.1^2 / 2 * h

/-- Coordinate description of the punctured toric realization. Over interior moments the fibers
are torus orbits. Only the open orbit requires a section and freeness. -/
structure Orbits (L : Type) (P : Set Plane) (x : Plane) extends Contact L x where
  act : Angle → ℝ × L → ℝ × L
  zero : ∀ p, act 0 p = p
  add : ∀ u v p, act (u + v) p = act u (act v p)
  periods : ∀ u, equivalent u 0 → ∀ p, act u p = p
  radius : ∀ u p, (act u p).1 = p.1
  invariant : ∀ u p, toContact.mom (act u p) = toContact.mom p
  into : ∀ p, 0 < p.1 → toContact.mom p ∈ cone P
  orbit : ∀ p q, 0 < p.1 → 0 < q.1 → toContact.mom p ∈ interior (cone P) → toContact.mom p = toContact.mom q →
    ∃ u, act u p = q
  free : ∀ p, 0 < p.1 → toContact.mom p ∈ interior (cone P) →
    ∀ u, act u p = p → equivalent u 0
  sec : Moment → ℝ × L
  lift : ∀ y ∈ interior (cone P), 0 < (sec y).1 ∧ toContact.mom (sec y) = y

def Orbits.param (a : Orbits L P x) (z : Coord) := a.act z.2 (a.sec z.1)

def base (P : Set Plane) (x : Plane) :=
  cut P x 3 (1/2) ∩ interior (cone P)

def domain (P : Set Plane) (x : Plane) := base P x ×ˢ box

theorem domain_borel (P : Set Plane) (x : Plane) : MeasurableSet (domain P x) :=
  ((closed_cut _ _ _ _).measurableSet.inter isOpen_interior.measurableSet).prod box_measurable

theorem domain_volume (P : Set Plane) (x : Plane) :
    volume (domain P x) = volume (cut P x 3 (1/2)) * ENNReal.ofReal period ^ 3 := by
  have hb : volume (base P x) = volume (cut P x 3 (1/2)) := by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have h : cut P x 3 (1/2) ⊆ base P x ∪ frontier (cone P) := by
      intro y hy
      by_cases ht : y ∈ interior (cone P)
      · exact Or.inl ⟨hy,ht⟩
      · exact Or.inr ⟨subset_closure hy.1,ht⟩
    exact (measure_mono h).trans ((measure_union_le _ _).trans (by rw [cone_frontier,add_zero]))
  rw [domain, Measure.volume_eq_prod, Measure.prod_prod, hb, box_volume]

variable (a : Orbits L P x)
theorem same (p : ℝ × L) (u v : Angle) :
    a.act u p = a.act v p ↔ a.act (u - v) p = p := by
  constructor
  · intro h
    rw [sub_eq_neg_add, a.add, h, ← a.add, neg_add_cancel, a.zero]
  · intro h
    calc
      _ = a.act (v + (u - v)) p := by rw [add_sub_cancel]
      _ = _ := by rw [a.add, h]

theorem single : InjOn a.param (domain P x) := by
  rintro ⟨y,u⟩ hy ⟨z,v⟩ hz e
  change a.act u (a.sec y) = a.act v (a.sec z) at e
  obtain ⟨hp,hm⟩ := a.lift y hy.1.2
  have eq := congrArg a.toContact.mom e
  rw [a.invariant,a.invariant,hm,(a.lift z hz.1.2).2] at eq
  subst z
  have h := a.free _ hp (hm.symm ▸ hy.1.2) _ ((same a _ _ _).mp e)
  have h' : equivalent u v := by
    obtain ⟨m,hm'⟩ := h
    exact ⟨m,fun i => by simpa using hm' i⟩
  exact Prod.ext rfl (uniqueness hy.2 hz.2 h')

theorem image_regular :
    a.param '' domain P x = {p | p.1 ∈ Ioc (0:ℝ) 1 ∧
      a.toContact.mom p ∈ interior (cone P)} := by
  ext p
  constructor
  · rintro ⟨⟨y,u⟩,hy,rfl⟩
    obtain ⟨hp,hm⟩ := a.lift y hy.1.2
    have t := hamiltonian a.toContact (a.sec y)
    rw [hm] at t
    have le : 3 * height x y ≤ 1/2 := hy.1.1.2
    change (a.act u (a.sec y)).1 ∈ Ioc (0:ℝ) 1 ∧
      a.toContact.mom (a.act u (a.sec y)) ∈ interior (cone P)
    rw [a.radius,a.invariant,hm]
    exact ⟨⟨hp,by nlinarith⟩,hy.1.2⟩
  · rintro ⟨⟨hp,hp'⟩,hy⟩
    obtain ⟨hs,hm⟩ := a.lift _ hy
    obtain ⟨u,hu⟩ := a.orbit _ p hs hp (hm.symm ▸ hy) hm
    obtain ⟨v,hv,he⟩ := representative u
    have hh : equivalent (u - v) 0 := by
      obtain ⟨m,h⟩ := he
      exact ⟨m,fun i => by simpa using h i⟩
    refine ⟨(a.toContact.mom p,v),⟨⟨⟨a.into p hp,?_⟩,hy⟩,hv⟩,?_⟩
    · change 3 * height x (a.toContact.mom p) ≤ 1/2
      rw [hamiltonian]
      nlinarith
    · exact ((same a _ _ _).mpr (a.periods _ hh _)).symm.trans hu

end RoundTwo.FG
