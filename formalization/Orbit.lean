import TauCeti.Analysis.Convex.LocalToGlobal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Local orbit geometry on the link. The chart data here are the intended
*outputs* of the splitting and moment normal form construction. -/

noncomputable section
open Set Filter Topology

namespace P6
abbrev Space := Circle × ℂ × ℂ
abbrev Tor := Circle × Circle × Circle
abbrev Plane := ℝ × ℝ

def act (t : Tor) (p : Space) : Space :=
  (t.1 * p.1, (t.2.1 : ℂ) * p.2.1, (t.2.2 : ℂ) * p.2.2)

def energy (z : ℂ) : ℝ := ‖z‖ ^ 2 / 2
def moment (p : Space) : Plane := (energy p.2.1, energy p.2.2)
def box (a : ℝ) := Ico 0 a ×ˢ Ico 0 a
def tube (a : ℝ) := moment ⁻¹' box a

theorem energy_nonneg (z : ℂ) : 0 ≤ energy z := by
  unfold energy
  positivity

@[simp] theorem energy_zero (z : ℂ) : energy z = 0 ↔ z = 0 := by
  simp [energy]

@[simp] theorem moment_act (t : Tor) (p : Space) : moment (act t p) = moment p := by
  simp [moment, energy, act]

theorem rotate {z w : ℂ} (h : energy z = energy w) :
    ∃ t : Circle, (t : ℂ) * z = w := by
  by_cases hz : z = 0
  · have hw : w = 0 := (energy_zero _).mp (h.symm.trans ((energy_zero _).mpr hz))
    exact ⟨1, by simp [hz, hw]⟩
  have hn : ‖w‖ = ‖z‖ := by
    unfold energy at h
    nlinarith [norm_nonneg z, norm_nonneg w]
  have unit : ‖w / z‖ = 1 := by
    rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hz)]
  exact ⟨⟨w / z, mem_sphere_zero_iff_norm.mpr unit⟩, div_mul_cancel₀ _ hz⟩

theorem orbit {p q : Space} : moment p = moment q ↔ ∃ t, act t p = q := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := rotate (congrArg Prod.fst h : energy p.2.1 = energy q.2.1)
    obtain ⟨v, hv⟩ := rotate (congrArg Prod.snd h : energy p.2.2 = energy q.2.2)
    exact ⟨(q.1 / p.1, u, v), by simp [act, hu, hv]⟩
  · rintro ⟨t, rfl⟩
    exact (moment_act t p).symm

theorem rotation_fixed (t : Circle) (z : ℂ) :
    (t : ℂ) * z = z ↔ energy z = 0 ∨ t = 1 := by
  rw [energy_zero]
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    exact Or.inr (Circle.coe_eq_one.mp (mul_right_cancel₀ hz (h.trans (one_mul z).symm)))
  · rintro (rfl | rfl) <;> simp

theorem fixed (t : Tor) (p : Space) : act t p = p ↔
    t.1 = 1 ∧ ((moment p).1 = 0 ∨ t.2.1 = 1) ∧ ((moment p).2 = 0 ∨ t.2.2 = 1) := by
  rw [show act t p = p ↔ t.1 * p.1 = p.1 ∧ (t.2.1 : ℂ) * p.2.1 = p.2.1 ∧
    (t.2.2 : ℂ) * p.2.2 = p.2.2 from by simp [act, Prod.ext_iff]]
  rw [mul_eq_right, rotation_fixed, rotation_fixed]
  rfl

def ray (u : Plane) : Space :=
  (1, (Real.sqrt (2 * u.1) : ℂ), (Real.sqrt (2 * u.2) : ℂ))

theorem energy_root {s : ℝ} (hs : 0 ≤ s) : energy (Real.sqrt (2 * s) : ℂ) = s := by
  rw [energy, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  ring

theorem moment_ray {a : ℝ} {u : Plane} (hu : u ∈ box a) : moment (ray u) = u :=
  Prod.ext (energy_root hu.1.1) (energy_root hu.2.1)

theorem continuous_section (t : Tor) : Continuous fun u => act t (ray u) := by
  unfold act ray
  fun_prop

theorem continuous_orbit (p : Space) : Continuous fun t => act t p := by
  unfold act
  fun_prop

variable {X G : Type*} [TopologicalSpace X] [Group G]

structure Chart (ρ : G → X → X) (μ : X → Plane) (a : ℝ) where
  pos : 0 < a
  e : OpenPartialHomeomorph X Space
  target_eq : e.target = tube a
  split : G ≃* Tor
  inv : ∀ g x, x ∈ e.source → ρ g x ∈ e.source
  equiv : ∀ g x, x ∈ e.source → e (ρ g x) = act (split g) (e x)
  normal : ∀ x, x ∈ e.source → μ x = moment (e x)


namespace Chart

variable {ρ : G → X → X} {μ : X → Plane} {a : ℝ} (c : Chart ρ μ a)

theorem mem_box {x : X} (hx : x ∈ c.e.source) : μ x ∈ box a := by
  rw [c.normal x hx]
  exact show c.e x ∈ tube a from c.target_eq ▸ c.e.map_source hx

theorem section_mem (t : Tor) {u : Plane} (hu : u ∈ box a) :
    act t (ray u) ∈ c.e.target := by
  rw [c.target_eq]
  change moment _ ∈ box a
  rwa [moment_act, moment_ray hu]

theorem section_value (t : Tor) {u : Plane} (hu : u ∈ box a) :
    μ (c.e.symm (act t (ray u))) = u := by
  have hm := c.section_mem t hu
  rw [c.normal _ (c.e.map_target hm), c.e.right_inv hm, moment_act, moment_ray hu]

theorem image_eq : μ '' c.e.source = box a := by
  refine Set.Subset.antisymm (image_subset_iff.mpr fun _ hx => c.mem_box hx) ?_
  intro u hu
  exact ⟨_, c.e.map_target (c.section_mem 1 hu), c.section_value 1 hu⟩

theorem convex_image : Convex ℝ (μ '' c.e.source) := by
  rw [c.image_eq]
  exact (convex_Ico 0 a).prod (convex_Ico 0 a)

theorem image_mem_nhdsWithin : ∀ W ⊆ c.e.source, IsOpen W →
    ∀ x ∈ W, μ '' W ∈ 𝓝[μ '' c.e.source] (μ x) := by
  intro W hW ho x hx
  have hu := c.mem_box (hW hx)
  obtain ⟨t, ht⟩ := orbit.mp ((moment_ray hu).trans (c.normal _ (hW hx)))
  let f : Plane → X := fun u => c.e.symm (act t (ray u))
  have hc : ContinuousAt f (μ x) :=
    (c.e.continuousAt_symm (c.section_mem t hu)).comp (f := fun u => act t (ray u)) (continuous_section t).continuousAt
  have he : f (μ x) = x := by
    unfold f
    rw [ht, c.e.left_inv (hW hx)]
  have hf : f ⁻¹' W ∈ 𝓝 (μ x) := hc (ho.mem_nhds (show f (μ x) ∈ W by rwa [he]))
  rw [c.image_eq]
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, hf, fun u h =>
    ⟨f u, h.1, c.section_value t h.2⟩⟩

theorem invariant (g : G) {x : X} (hx : x ∈ c.e.source) : μ (ρ g x) = μ x := by
  rw [c.normal _ (c.inv g _ hx), c.equiv g _ hx, moment_act, ← c.normal _ hx]

theorem fiber {x : X} (hx : x ∈ c.e.source) :
    c.e.source ∩ μ ⁻¹' {μ x} = Set.range (fun g => ρ g x) := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    have he : moment (c.e x) = moment (c.e y) := by
      rw [← c.normal _ hx, ← c.normal _ hy]
      exact Eq.symm (show μ y = μ x from h)
    obtain ⟨t, ht⟩ := orbit.mp he
    exact ⟨c.split.symm t, c.e.injOn (c.inv _ _ hx) hy (by
      rw [c.equiv _ _ hx, c.split.apply_symm_apply, ht])⟩
  · rintro ⟨g, rfl⟩
    exact ⟨c.inv _ _ hx, c.invariant _ hx⟩

theorem preconnected (v : Plane) : IsPreconnected (c.e.source ∩ μ ⁻¹' {v}) := by
  rcases (c.e.source ∩ μ ⁻¹' {v}).eq_empty_or_nonempty with he | ⟨x, hx, hv⟩
  · rw [he]
    exact isPreconnected_empty
  change μ x = v at hv
  subst v
  rw [c.fiber hx]
  have hm (t : Tor) : act t (c.e x) ∈ c.e.target := by
    rw [c.target_eq]
    change moment _ ∈ box a
    rw [moment_act, ← c.normal _ hx]
    exact c.mem_box hx
  have hf (t : Tor) : c.e.symm (act t (c.e x)) = ρ (c.split.symm t) x := by
    rw [← c.e.left_inv (c.inv (c.split.symm t) _ hx), c.equiv _ _ hx, c.split.apply_symm_apply]
  have hr : Set.range (fun g => ρ g x) =
      Set.range (fun t => c.e.symm (act t (c.e x))) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨c.split g, by dsimp only; rw [hf, c.split.symm_apply_apply]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, (hf t).symm⟩
  rw [hr]
  exact isPreconnected_range (continuous_iff_continuousAt.mpr fun t =>
    (c.e.continuousAt_symm (hm t)).comp (f := fun t => act t (c.e x)) (continuous_orbit (c.e x)).continuousAt)


theorem stabilizer (g : G) {x : X} (hx : x ∈ c.e.source) :
    ρ g x = x ↔ (c.split g).1 = 1 ∧
      ((μ x).1 = 0 ∨ (c.split g).2.1 = 1) ∧ ((μ x).2 = 0 ∨ (c.split g).2.2 = 1) := by
  rw [c.normal _ hx, ← fixed, ← c.equiv g x hx]
  exact ⟨congrArg c.e, c.e.injOn (c.inv _ _ hx) hx⟩

theorem interior (g : G) {x : X} (hx : x ∈ c.e.source)
    (h₁ : 0 < (μ x).1) (h₂ : 0 < (μ x).2) : ρ g x = x ↔ g = 1 := by
  rw [c.stabilizer _ hx, ← c.split.injective.eq_iff (a := g) (b := 1), map_one]
  simp only [h₁.ne', h₂.ne', false_or, Prod.ext_iff, Prod.fst_one, Prod.snd_one]

theorem corner (g : G) {x : X} (hx : x ∈ c.e.source) (h : μ x = 0) :
    ρ g x = x ↔ (c.split g).1 = 1 := by
  simp [c.stabilizer _ hx, h]

def first : Circle →* G where
  toFun t := c.split.symm (1, t, 1)
  map_one' := c.split.symm.map_one
  map_mul' t u := by
    rw [← map_mul]
    simp

def second : Circle →* G where
  toFun t := c.split.symm (1, 1, t)
  map_one' := c.split.symm.map_one
  map_mul' t u := by
    rw [← map_mul]
    simp

@[simp] theorem split_first (t : Circle) : c.split (c.first t) = (1, t, 1) :=
  c.split.apply_symm_apply _

@[simp] theorem split_second (t : Circle) : c.split (c.second t) = (1, 1, t) :=
  c.split.apply_symm_apply _

theorem primitive :
    Function.LeftInverse (fun g => (c.split g).2.1) c.first ∧
    Function.LeftInverse (fun g => (c.split g).2.2) c.second := by
  constructor <;> intro t <;> simp

theorem periods (t : ℝ) :
    (c.first (Circle.exp t) = 1 ↔ ∃ n : ℤ, t = n * (2 * Real.pi)) ∧
    (c.second (Circle.exp t) = 1 ↔ ∃ n : ℤ, t = n * (2 * Real.pi)) := by
  rw [← Circle.exp_eq_one]
  exact ⟨(c.primitive.1.injective.eq_iff' (map_one c.first)),
    (c.primitive.2.injective.eq_iff' (map_one c.second))⟩

theorem first_side (g : G) {x : X} (hx : x ∈ c.e.source)
    (h₁ : (μ x).1 = 0) (h₂ : 0 < (μ x).2) : ρ g x = x ↔ g ∈ Set.range c.first := by
  simp only [c.stabilizer _ hx, h₁, h₂.ne', true_or, false_or, true_and]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨(c.split g).2.1, c.split.injective (by simp [Prod.ext_iff, h, k])⟩
  · rintro ⟨t, rfl⟩
    simp

theorem second_side (g : G) {x : X} (hx : x ∈ c.e.source)
    (h₁ : 0 < (μ x).1) (h₂ : (μ x).2 = 0) : ρ g x = x ↔ g ∈ Set.range c.second := by
  simp only [c.stabilizer _ hx, h₂, h₁.ne', true_or, false_or, and_true]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨(c.split g).2.2, c.split.injective (by simp [Prod.ext_iff, h, k])⟩
  · rintro ⟨t, rfl⟩
    simp

theorem tube_ball (p : Space) : p ∈ tube a ↔
    p.2 ∈ Metric.ball (0 : ℂ × ℂ) (Real.sqrt (2 * a)) := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
    Real.lt_sqrt (norm_nonneg _), Real.lt_sqrt (norm_nonneg _)]
  change (energy p.2.1 ∈ Ico 0 a ∧ energy p.2.2 ∈ Ico 0 a) ↔ _
  simp only [mem_Ico, energy_nonneg, true_and]
  unfold energy
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem zero_iff (p : Space) : moment p = 0 ↔ p.2 = 0 := by
  simp [moment, Prod.ext_iff]

def punctured (a : ℝ) := Metric.ball (0 : ℂ × ℂ) (Real.sqrt (2 * a)) \ {(0 : ℂ × ℂ)}

theorem punctured_image {x : X} (hx : x ∈ c.e.source) (h : μ x = 0) :
    c.e '' (c.e.source \ Set.range (fun g => ρ g x)) = univ ×ˢ punctured a := by
  rw [← c.fiber hx, h]
  ext p
  have hm : p ∈ univ ×ˢ punctured a ↔ p ∈ c.e.target ∧ moment p ≠ 0 := by
    rw [c.target_eq, tube_ball, ne_eq, zero_iff]
    exact ⟨fun hp => hp.2, fun hp => ⟨mem_univ _, hp⟩⟩
  rw [hm]
  constructor
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    exact ⟨c.e.map_source hy, fun he => hn ⟨hy, (c.normal y hy).trans he⟩⟩
  · rintro ⟨hp, hn⟩
    have hy := c.e.map_target hp
    refine ⟨_, ⟨hy, fun hs => hn ?_⟩, c.e.right_inv hp⟩
    have he : μ (c.e.symm p) = 0 := hs.2
    rwa [c.normal _ hy, c.e.right_inv hp] at he

def puncturedProduct {x : X} (hx : x ∈ c.e.source) (h : μ x = 0) :
    ↥(c.e.source \ Set.range (fun g => ρ g x)) ≃ₜ Circle × ↥(punctured a) :=
  (c.e.homeomorphOfImageSubsetSource Set.sdiff_subset (c.punctured_image hx h)).trans
    ((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.Set.univ Circle).prodCongr (Homeomorph.refl _)))

theorem isConvexChart : TauCeti.IsConvexChart μ c.e.source :=
  ⟨c.e.open_source, c.convex_image, c.image_mem_nhdsWithin, c.preconnected⟩
theorem open_tube (a : ℝ) : IsOpen (tube a) := by
  have he : tube a = Prod.snd ⁻¹' Metric.ball (0 : ℂ × ℂ) (Real.sqrt (2 * a)) :=
    Set.ext fun p => tube_ball p
  rw [he]
  exact Metric.isOpen_ball.preimage continuous_snd

theorem shrink {W : Set Space} (ho : IsOpen W) (hc : ∀ t : Circle, (t, 0, 0) ∈ W) :
    ∃ b : ℝ, 0 < b ∧ tube b ⊆ W := by
  have hs : (univ : Set Circle) ×ˢ {(0 : ℂ × ℂ)} ⊆ W := by
    rintro ⟨t, z⟩ ⟨_, hz⟩
    change z = 0 at hz
    subst z
    exact hc t
  obtain ⟨u, v, _, hv, hu, hz, hw⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton ho hs
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hv _ (hz (mem_singleton _))
  refine ⟨r ^ 2 / 2, by positivity, ?_⟩
  intro p hp
  refine hw ⟨hu (mem_univ p.1), hr' ?_⟩
  have h := (tube_ball p).mp hp
  rwa [show 2 * (r ^ 2 / 2) = r ^ 2 by ring, Real.sqrt_sq hr.le] at h

/-- The target of a whole-orbit chart may be nonrectangular.
Shrink it while retaining every point over the corner. -/
theorem from_open (e : OpenPartialHomeomorph X Space) (s : G ≃* Tor)
    (center : ∀ t : Circle, (t, 0, 0) ∈ e.target)
    (stable : ∀ g x, x ∈ e.source → ρ g x ∈ e.source)
    (eqv : ∀ g x, x ∈ e.source → e (ρ g x) = act (s g) (e x))
    (norm : ∀ x, x ∈ e.source → μ x = moment (e x)) :
    ∃ (b : ℝ) (d : Chart ρ μ b), d.e.source ⊆ e.source ∧ d.split = s ∧
      (∀ x ∈ d.e.source, d.e x = e x) ∧
      (∀ x ∈ e.source, μ x = 0 → x ∈ d.e.source) := by
  obtain ⟨b, hb, ht⟩ := shrink e.open_target center
  let d : Chart ρ μ b := {
    pos := hb
    e := (e.symm.restrOpen (tube b) (open_tube b)).symm
    target_eq := show e.target ∩ tube b = tube b from inter_eq_self_of_subset_right ht
    split := s
    inv := by
      intro g x hx
      refine ⟨stable g x hx.1, ?_⟩
      change moment (e (ρ g x)) ∈ box b
      rw [eqv _ _ hx.1, moment_act]
      exact hx.2
    equiv := fun g x hx => eqv g x hx.1
    normal := fun x hx => norm x hx.1 }
  refine ⟨b, d, fun x hx => hx.1, rfl, fun _ _ => rfl, ?_⟩
  intro x hx hz
  refine ⟨hx, ?_⟩
  change moment (e x) ∈ box b
  rw [← norm _ hx, hz]
  exact ⟨⟨le_rfl, hb⟩, ⟨le_rfl, hb⟩⟩

/-- Nonvacuity at the level of the model, independently of the intrinsic application. -/
def standard (ha : 0 < a) : Chart act moment a where
  pos := ha
  e := OpenPartialHomeomorph.ofSet _ (open_tube a)
  target_eq := rfl
  split := MulEquiv.refl _
  inv t p hp := by
    change moment (act t p) ∈ box a
    rw [moment_act]
    exact hp
  equiv _ _ _ := rfl
  normal _ _ := rfl

/-- Recover the statements for the full normalized moment map, even when
the two local coordinates are different at different vertices. -/
theorem affine_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : X → E) (L : Plane →ᵃ[ℝ] E) (r : E → Plane)
    (hr : Continuous r) (hl : Function.LeftInverse r L)
    (hν : ∀ y ∈ c.e.source, ν y = L (μ y)) :
    TauCeti.IsConvexChart ν c.e.source ∧
    ∀ x ∈ c.e.source, c.e.source ∩ ν ⁻¹' {ν x} = Set.range (fun g => ρ g x) := by
  have hread (y : X) (hy : y ∈ c.e.source) : r (ν y) = μ y := by
    rw [hν y hy, hl (μ y)]
  have hf (x : X) (hx : x ∈ c.e.source) :
      c.e.source ∩ ν ⁻¹' {ν x} = c.e.source ∩ μ ⁻¹' {μ x} := by
    ext y
    constructor
    · rintro ⟨hy, he⟩
      refine ⟨hy, ?_⟩
      change μ y = μ x
      rw [← hread _ hy, ← hread _ hx, show ν y = ν x from he]
    · rintro ⟨hy, he⟩
      refine ⟨hy, ?_⟩
      change ν y = ν x
      rw [hν _ hy, hν _ hx, show μ y = μ x from he]
  refine ⟨⟨c.e.open_source, ?_, ?_, ?_⟩, fun x hx => (hf x hx).trans (c.fiber hx)⟩
  · have heq : ν '' c.e.source = L '' (μ '' c.e.source) := by
      rw [Set.image_image]
      exact Set.image_congr hν
    rw [heq]
    exact c.convex_image.affine_image L
  · intro W hw ho x hx
    obtain ⟨s, hs, hs'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (c.image_mem_nhdsWithin W hw ho x hx)
    rw [← hread x (hw hx)] at hs
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨r ⁻¹' s, hr.continuousAt hs, ?_⟩
    rintro _ ⟨hy, y, hy', rfl⟩
    have hys : μ y ∈ s := (hread _ hy') ▸ (show r (ν y) ∈ s from hy)
    obtain ⟨z, hz, he⟩ := hs' ⟨hys, y, hy', rfl⟩
    exact ⟨z, hz, by rw [hν _ (hw hz), hν _ hy', he]⟩
  · intro v
    rcases (c.e.source ∩ ν ⁻¹' {v}).eq_empty_or_nonempty with he | ⟨x, hx, hv⟩
    · rw [he]
      exact isPreconnected_empty
    change ν x = v at hv
    subst v
    rw [hf _ hx]
    exact c.preconnected _

theorem regular_point : ∃ x ∈ c.e.source, 0 < (μ x).1 ∧ 0 < (μ x).2 := by
  have ht := c.pos
  have hm : (a/2, a/2) ∈ μ '' c.e.source := by
    rw [c.image_eq]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨x, hx, h⟩ := hm
  refine ⟨x, hx, ?_⟩
  rw [h]
  exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-- Even an algebraic splitting in these coordinates is topological for
compact G with continuous orbit maps. The interior detects all three factors. -/
theorem continuous_split [TopologicalSpace G] [CompactSpace G]
    (ha : ∀ x, Continuous fun g => ρ g x) :
    Continuous c.split ∧ Continuous c.split.symm ∧ Continuous c.first ∧ Continuous c.second := by
  obtain ⟨x, hx, h₁, h₂⟩ := c.regular_point
  rw [c.normal _ hx] at h₁ h₂
  have hn : (c.e x).2.1 ≠ 0 := fun he => h₁.ne' ((energy_zero _).mpr he)
  have hm : (c.e x).2.2 ≠ 0 := fun he => h₂.ne' ((energy_zero _).mpr he)
  have hi : Function.Injective (fun t => act t (c.e x)) := by
    intro t u h
    simp only [act, Prod.mk.injEq] at h
    exact Prod.ext (mul_right_cancel h.1)
      (Prod.ext (Circle.ext (mul_right_cancel₀ hn h.2.1)) (Circle.ext (mul_right_cancel₀ hm h.2.2)))
  have hs : Continuous c.split := by
    rw [((continuous_orbit (c.e x)).isClosedEmbedding hi).isEmbedding.continuous_iff]
    have he : (fun t => act t (c.e x)) ∘ c.split = c.e ∘ (fun g => ρ g x) :=
      funext fun g => (c.equiv g _ hx).symm
    rw [he]
    exact c.e.continuousOn.comp_continuous (ha x) (fun g => c.inv g _ hx)
  have ht : Continuous c.split.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := c.split.toEquiv) hs).symm.continuous
  exact ⟨hs, ht, ht.comp (show Continuous fun t : Circle => ((1,t,1) : Tor) by fun_prop),
    ht.comp (show Continuous fun t : Circle => ((1,1,t) : Tor) by fun_prop)⟩


end Chart
end P6

#check IsProperMap.convex_range_of_isConvexChart
#check IsProperMap.isPreconnected_preimage_singleton_of_isConvexChart

#check P6.rotate
#print axioms P6.rotate
#check P6.orbit
#print axioms P6.orbit
#check P6.fixed
#print axioms P6.fixed
#check P6.moment_ray
#print axioms P6.moment_ray
#check P6.continuous_section
#print axioms P6.continuous_section
#check P6.continuous_orbit
#print axioms P6.continuous_orbit
#check P6.Chart.image_eq
#print axioms P6.Chart.image_eq
#check P6.Chart.convex_image
#print axioms P6.Chart.convex_image
#check P6.Chart.image_mem_nhdsWithin
#print axioms P6.Chart.image_mem_nhdsWithin
#check P6.Chart.invariant
#print axioms P6.Chart.invariant
#check P6.Chart.fiber
#print axioms P6.Chart.fiber
#check P6.Chart.preconnected
#print axioms P6.Chart.preconnected
#check P6.Chart.isConvexChart
#print axioms P6.Chart.isConvexChart
#check P6.Chart.stabilizer
#print axioms P6.Chart.stabilizer
#check P6.Chart.interior
#print axioms P6.Chart.interior
#check P6.Chart.corner
#print axioms P6.Chart.corner
#check P6.Chart.primitive
#print axioms P6.Chart.primitive
#check P6.Chart.periods
#print axioms P6.Chart.periods
#check P6.Chart.first_side
#print axioms P6.Chart.first_side
#check P6.Chart.second_side
#print axioms P6.Chart.second_side
#check P6.Chart.tube_ball
#print axioms P6.Chart.tube_ball
#check P6.Chart.punctured_image
#print axioms P6.Chart.punctured_image
#check P6.Chart.puncturedProduct
#print axioms P6.Chart.puncturedProduct
#check P6.Chart.shrink
#print axioms P6.Chart.shrink
#check P6.Chart.from_open
#print axioms P6.Chart.from_open
#check P6.Chart.standard
#print axioms P6.Chart.standard
#check P6.Chart.affine_transfer
#print axioms P6.Chart.affine_transfer
#check P6.Chart.regular_point
#print axioms P6.Chart.regular_point
#check P6.Chart.continuous_split
#print axioms P6.Chart.continuous_split