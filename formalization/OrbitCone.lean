import Orbit

/-! P6 on a cone chart, and restriction along an actual link inclusion. -/

noncomputable section
open Set Filter Topology

namespace P6

abbrev ConeSpace := ℝ × Space
abbrev Values := ℝ × Plane

def coneAct (t : Tor) (p : ConeSpace) : ConeSpace := (p.1, act t p.2)
def coneMoment (p : ConeSpace) : Values := (p.1, moment p.2)
def coneRay (u : Values) : ConeSpace := (u.1, ray u.2)

@[simp] theorem cone_invariant (t : Tor) (p : ConeSpace) :
    coneMoment (coneAct t p) = coneMoment p := by simp [coneMoment, coneAct]

theorem cone_orbit {p q : ConeSpace} :
    coneMoment p = coneMoment q ↔ ∃ t, coneAct t p = q := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := orbit.mp (congrArg Prod.snd h : moment p.2 = moment q.2)
    have h₁ := congrArg Prod.fst h
    exact ⟨t, Prod.ext h₁ ht⟩
  · rintro ⟨t, rfl⟩
    exact (cone_invariant _ _).symm

theorem cone_ray {a : ℝ} {u : Values} (hu : u.2 ∈ box a) :
    coneMoment (coneRay u) = u := Prod.ext rfl (moment_ray hu)

theorem cone_section (t : Tor) : Continuous fun u => coneAct t (coneRay u) :=
  continuous_fst.prodMk ((continuous_section t).comp continuous_snd)

variable {Y X G : Type*} [TopologicalSpace Y] [TopologicalSpace X] [Group G]

/-- An open equivariant cone chart with first component the Reeb moment
and second and third components the primitive normal moments. -/
structure ConeChart (ρ : G → Y → Y) (ν : Y → Values) (I : Set ℝ) (a : ℝ) where
  pos : 0 < a
  convex : Convex ℝ I
  level : (1:ℝ)/2 ∈ I
  e : OpenPartialHomeomorph Y ConeSpace
  target_eq : e.target = I ×ˢ tube a
  split : G ≃* Tor
  inv : ∀ g y, y ∈ e.source → ρ g y ∈ e.source
  equiv : ∀ g y, y ∈ e.source → e (ρ g y) = coneAct (split g) (e y)
  normal : ∀ y, y ∈ e.source → ν y = coneMoment (e y)

namespace ConeChart

variable {ρ : G → Y → Y} {ν : Y → Values} {I : Set ℝ} {a : ℝ} (c : ConeChart ρ ν I a)

theorem mem_box {y : Y} (hy : y ∈ c.e.source) : ν y ∈ I ×ˢ box a := by
  rw [c.normal y hy]
  exact show c.e y ∈ I ×ˢ tube a from c.target_eq ▸ c.e.map_source hy

theorem section_mem (t : Tor) {u : Values} (hu : u ∈ I ×ˢ box a) :
    coneAct t (coneRay u) ∈ c.e.target := by
  rw [c.target_eq]
  change coneMoment (coneAct t (coneRay u)) ∈ I ×ˢ box a
  rwa [cone_invariant, cone_ray hu.2]

theorem section_value (t : Tor) {u : Values} (hu : u ∈ I ×ˢ box a) :
    ν (c.e.symm (coneAct t (coneRay u))) = u := by
  have hm := c.section_mem t hu
  rw [c.normal _ (c.e.map_target hm), c.e.right_inv hm, cone_invariant, cone_ray hu.2]

theorem image_eq : ν '' c.e.source = I ×ˢ box a := by
  refine Set.Subset.antisymm (image_subset_iff.mpr fun _ hy => c.mem_box hy) ?_
  intro u hu
  exact ⟨_, c.e.map_target (c.section_mem 1 hu), c.section_value 1 hu⟩

theorem image_mem_nhdsWithin : ∀ W ⊆ c.e.source, IsOpen W →
    ∀ y ∈ W, ν '' W ∈ 𝓝[ν '' c.e.source] (ν y) := by
  intro W hW ho y hy
  have hu := c.mem_box (hW hy)
  obtain ⟨t, ht⟩ := cone_orbit.mp ((cone_ray hu.2).trans (c.normal _ (hW hy)))
  let f : Values → Y := fun u => c.e.symm (coneAct t (coneRay u))
  have hc : ContinuousAt f (ν y) :=
    (c.e.continuousAt_symm (c.section_mem t hu)).comp
      (f := fun u => coneAct t (coneRay u)) (cone_section t).continuousAt
  have he : f (ν y) = y := by
    unfold f
    rw [ht, c.e.left_inv (hW hy)]
  have hf : f ⁻¹' W ∈ 𝓝 (ν y) := hc (ho.mem_nhds (show f (ν y) ∈ W by rwa [he]))
  rw [c.image_eq]
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, hf, fun u h =>
    ⟨f u, h.1, c.section_value t h.2⟩⟩

theorem invariant (g : G) {y : Y} (hy : y ∈ c.e.source) : ν (ρ g y) = ν y := by
  rw [c.normal _ (c.inv g _ hy), c.equiv g _ hy, cone_invariant, ← c.normal _ hy]

theorem fiber {y : Y} (hy : y ∈ c.e.source) :
    c.e.source ∩ ν ⁻¹' {ν y} = Set.range (fun g => ρ g y) := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    have he : coneMoment (c.e y) = coneMoment (c.e z) := by
      rw [← c.normal _ hy, ← c.normal _ hz]
      exact Eq.symm (show ν z = ν y from h)
    obtain ⟨t, ht⟩ := cone_orbit.mp he
    exact ⟨c.split.symm t, c.e.injOn (c.inv _ _ hy) hz (by
      rw [c.equiv _ _ hy, c.split.apply_symm_apply, ht])⟩
  · rintro ⟨g, rfl⟩
    exact ⟨c.inv _ _ hy, c.invariant _ hy⟩

theorem isConvexChart : TauCeti.IsConvexChart ν c.e.source := by
  refine ⟨c.e.open_source, ?_, c.image_mem_nhdsWithin, ?_⟩
  · rw [c.image_eq]
    exact c.convex.prod ((convex_Ico 0 a).prod (convex_Ico 0 a))
  intro v
  rcases (c.e.source ∩ ν ⁻¹' {v}).eq_empty_or_nonempty with he | ⟨y, hy, hv⟩
  · rw [he]
    exact isPreconnected_empty
  change ν y = v at hv
  subst v
  rw [c.fiber hy]
  have hm (t : Tor) : coneAct t (c.e y) ∈ c.e.target := by
    rw [c.target_eq]
    change coneMoment (coneAct t (c.e y)) ∈ I ×ˢ box a
    rw [cone_invariant, ← c.normal _ hy]
    exact c.mem_box hy
  have hf (t : Tor) : c.e.symm (coneAct t (c.e y)) = ρ (c.split.symm t) y := by
    rw [← c.e.left_inv (c.inv (c.split.symm t) _ hy), c.equiv _ _ hy, c.split.apply_symm_apply]
  have hr : Set.range (fun g => ρ g y) =
      Set.range (fun t => c.e.symm (coneAct t (c.e y))) := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨c.split g, by dsimp only; rw [hf, c.split.symm_apply_apply]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, (hf t).symm⟩
  have hc : Continuous fun t => coneAct t (c.e y) :=
    continuous_const.prodMk (continuous_orbit _)
  rw [hr]
  exact isPreconnected_range (continuous_iff_continuousAt.mpr fun t =>
    (c.e.continuousAt_symm (hm t)).comp (f := fun t => coneAct t (c.e y)) hc.continuousAt)

theorem stabilizer (g : G) {y : Y} (hy : y ∈ c.e.source) :
    ρ g y = y ↔ (c.split g).1 = 1 ∧
      ((ν y).2.1 = 0 ∨ (c.split g).2.1 = 1) ∧ ((ν y).2.2 = 0 ∨ (c.split g).2.2 = 1) := by
  rw [c.normal _ hy]
  change _ ↔ (c.split g).1 = 1 ∧
      ((moment (c.e y).2).1 = 0 ∨ (c.split g).2.1 = 1) ∧
      ((moment (c.e y).2).2 = 0 ∨ (c.split g).2.2 = 1)
  rw [← fixed]
  constructor
  · intro h
    exact congrArg Prod.snd ((c.equiv _ _ hy).symm.trans (congrArg c.e h))
  · intro h
    apply c.e.injOn (c.inv _ _ hy) hy
    rw [c.equiv _ _ hy]
    exact Prod.ext rfl h

/-- Identify the normalized link in the original space via the inclusion
and radial projection. The inclusion need only satisfy the level-set law
on the chart. -/
def link (i : X → Y) (pr : Y → X) (hi : Continuous i) (hp : Continuous pr)
    (left : Function.LeftInverse pr i) (hr : ∀ x, (ν (i x)).1 = 1/2)
    (right : ∀ y ∈ c.e.source, (ν y).1 = 1/2 → i (pr y) = y)
    (σ : G → X → X) (compat : ∀ g x, i (σ g x) = ρ g (i x)) :
    Chart σ (fun x => (ν (i x)).2) a := by
  let j : Space → ConeSpace := fun p => (1/2, p)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hjm : MapsTo j (tube a) c.e.target := by
    rw [c.target_eq]
    exact fun _ h => ⟨c.level, h⟩
  have hg {p : Space} (h : p ∈ tube a) :
      i (pr (c.e.symm (j p))) = c.e.symm (j p) := by
    apply right _ (c.e.map_target (hjm h))
    rw [c.normal _ (c.e.map_target (hjm h)), c.e.right_inv (hjm h)]
    rfl
  let e : OpenPartialHomeomorph X Space := {
    toFun := fun x => (c.e (i x)).2
    invFun := fun p => pr (c.e.symm (j p))
    source := i ⁻¹' c.e.source
    target := tube a
    map_source' := by
      intro x hx
      have h := c.e.map_source (show i x ∈ c.e.source from hx)
      rw [c.target_eq] at h
      exact h.2
    map_target' := by
      intro p h
      change i (pr _) ∈ c.e.source
      rw [hg h]
      exact c.e.map_target (hjm h)
    left_inv' := by
      intro x h
      have he : (c.e (i x)).1 = 1 / 2 :=
        (congrArg Prod.fst (c.normal (i x) h)).symm.trans (hr x)
      have H : j (c.e (i x)).2 = c.e (i x) := Prod.ext he.symm rfl
      rw [H, c.e.left_inv h, left x]
    right_inv' := by
      intro p h
      rw [hg h, c.e.right_inv (hjm h)]
    continuousOn_toFun := continuous_snd.comp_continuousOn
      (c.e.continuousOn.comp hi.continuousOn fun _ hx => hx)
    continuousOn_invFun := hp.comp_continuousOn
      (c.e.symm.continuousOn.comp hj.continuousOn hjm)
    open_source := c.e.open_source.preimage hi
    open_target := Chart.open_tube _ }
  exact {
    pos := c.pos
    e := e
    target_eq := rfl
    split := c.split
    inv := by
      intro g x hx
      change i (σ g x) ∈ c.e.source
      rw [compat]
      exact c.inv _ _ hx
    equiv := by
      intro g x hx
      change (c.e (i (σ g x))).2 = act (c.split g) (c.e (i x)).2
      rw [compat, c.equiv _ _ hx]
      rfl
    normal := fun x hx => congrArg Prod.snd (c.normal (i x) hx) }

theorem shrink {W : Set ConeSpace} (ho : IsOpen W)
    (hc : ∀ t : Circle, (1/2, t, 0, 0) ∈ W) :
    ∃ l r b : ℝ, 1/2 ∈ Ioo l r ∧ 0 < b ∧ Ioo l r ×ˢ tube b ⊆ W := by
  have hs : ({(1:ℝ)/2} : Set ℝ) ×ˢ (univ ×ˢ {(0 : ℂ × ℂ)}) ⊆ W := by
    rintro ⟨s, t, z⟩ ⟨hs, _, hz⟩
    change s = 1/2 at hs
    change z = 0 at hz
    subst s z
    exact hc t
  obtain ⟨u, v, hu, hv, hz, ht, hw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ.prod isCompact_singleton) ho hs
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds (hz (mem_singleton _)))
  obtain ⟨b, hb, hs'⟩ := Chart.shrink hv (fun t => ht ⟨mem_univ t, rfl⟩)
  exact ⟨l, r, b, ⟨hl, hr⟩, hb, fun _ hp => hw ⟨hsub hp.1, hs' hp.2⟩⟩

theorem from_open (e : OpenPartialHomeomorph Y ConeSpace) (s : G ≃* Tor)
    (center : ∀ t : Circle, (1/2, t, 0, 0) ∈ e.target)
    (stable : ∀ g y, y ∈ e.source → ρ g y ∈ e.source)
    (eqv : ∀ g y, y ∈ e.source → e (ρ g y) = coneAct (s g) (e y))
    (norm : ∀ y, y ∈ e.source → ν y = coneMoment (e y)) :
    ∃ (l r b : ℝ) (d : ConeChart ρ ν (Ioo l r) b), d.e.source ⊆ e.source ∧ d.split = s ∧
      (∀ y ∈ d.e.source, d.e y = e y) ∧
      (∀ y ∈ e.source, ν y = (1/2, 0) → y ∈ d.e.source) := by
  obtain ⟨l, r, b, hr, hb, ht⟩ := shrink e.open_target center
  let d : ConeChart ρ ν (Ioo l r) b := {
    pos := hb
    convex := convex_Ioo _ _
    level := hr
    e := (e.symm.restrOpen (Ioo l r ×ˢ tube b) (isOpen_Ioo.prod (Chart.open_tube b))).symm
    target_eq := show e.target ∩ (Ioo l r ×ˢ tube b) = _ from inter_eq_self_of_subset_right ht
    split := s
    inv := by
      intro g y hy
      refine ⟨stable g y hy.1, ?_⟩
      change coneMoment (e (ρ g y)) ∈ Ioo l r ×ˢ box b
      rw [eqv _ _ hy.1, cone_invariant]
      exact hy.2
    equiv := fun g y hy => eqv g y hy.1
    normal := fun y hy => norm y hy.1 }
  refine ⟨l, r, b, d, fun y hy => hy.1, rfl, fun _ _ => rfl, ?_⟩
  intro y hy hz
  refine ⟨hy, ?_⟩
  change coneMoment (e y) ∈ Ioo l r ×ˢ box b
  rw [← norm _ hy, hz]
  exact ⟨hr, ⟨le_rfl, hb⟩, ⟨le_rfl, hb⟩⟩

def rearrange : ConeSpace ≃ₜ Circle × ℝ × ℂ × ℂ where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def transverse (I : Set ℝ) (a : ℝ) (S : Set ℝ) :=
  (I ×ˢ Metric.ball (0 : ℂ × ℂ) (Real.sqrt (2 * a))) \ (S ×ˢ {(0 : ℂ × ℂ)})

/-- Removing the corner at a specified set of Reeb moment levels. -/
def puncture (S : Set ℝ) :
    ↥(c.e.source \ ν ⁻¹' (S ×ˢ {(0 : Plane)})) ≃ₜ Circle × ↥(transverse I a S) := by
  let f := c.e.trans rearrange.toOpenPartialHomeomorph
  have he : f '' (c.e.source \ ν ⁻¹' (S ×ˢ {(0 : Plane)})) = univ ×ˢ transverse I a S := by
    have hm (p : ConeSpace) : rearrange p ∈ univ ×ˢ transverse I a S ↔
        p ∈ c.e.target ∧ coneMoment p ∉ S ×ˢ {(0 : Plane)} := by
      rw [c.target_eq]
      change (p.2.1 ∈ univ ∧ (p.1 ∈ I ∧ p.2.2 ∈ Metric.ball 0 (Real.sqrt (2 * a))) ∧
          ¬ (p.1 ∈ S ∧ p.2.2 = 0)) ↔
          (p.1 ∈ I ∧ p.2 ∈ tube a) ∧ ¬ (p.1 ∈ S ∧ moment p.2 = 0)
      rw [Chart.tube_ball, Chart.zero_iff]
      exact and_iff_right (mem_univ _)
    ext p
    constructor
    · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
      refine (hm (c.e y)).mpr ⟨c.e.map_source hy, ?_⟩
      rw [← c.normal _ hy]
      exact hn
    · intro h
      have hh := (hm (rearrange.symm p)).mp (by rwa [rearrange.apply_symm_apply])
      have hy := c.e.map_target hh.1
      refine ⟨c.e.symm (rearrange.symm p), ⟨hy, ?_⟩, ?_⟩
      · rw [Set.mem_preimage, c.normal _ hy, c.e.right_inv hh.1]
        exact hh.2
      · change rearrange (c.e _) = p
        rw [c.e.right_inv hh.1, rearrange.apply_symm_apply]
  have hs : c.e.source \ ν ⁻¹' (S ×ˢ {(0 : Plane)}) ⊆ f.source :=
    fun _ h => ⟨h.1, mem_univ _⟩
  exact (f.homeomorphOfImageSubsetSource hs he).trans
    ((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.Set.univ Circle).prodCongr (Homeomorph.refl _)))

def removeOrbit {y : Y} (hy : y ∈ c.e.source) (h : (ν y).2 = 0) :
    ↥(c.e.source \ Set.range (fun g => ρ g y)) ≃ₜ Circle × ↥(transverse I a {(ν y).1}) := by
  have he : c.e.source \ Set.range (fun g => ρ g y) =
      c.e.source \ ν ⁻¹' ({(ν y).1} ×ˢ {(0 : Plane)}) := by
    rw [← c.fiber hy]
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod,
      Prod.ext_iff, h]
    tauto
  exact (Homeomorph.setCongr he).trans (c.puncture _)

def removeStratum :
    ↥(c.e.source \ ν ⁻¹' (univ ×ˢ {(0 : Plane)})) ≃ₜ Circle × ↥I × ↥(Chart.punctured a) := by
  have he : transverse I a univ = I ×ˢ Chart.punctured a := by
    ext z
    simp only [transverse, Chart.punctured, mem_prod, Set.mem_sdiff, mem_univ, true_and, and_assoc]
  exact (c.puncture univ).trans ((Homeomorph.refl _).prodCongr
    ((Homeomorph.setCongr he).trans (Homeomorph.Set.prod _ _)))

end ConeChart
end P6


#check P6.cone_orbit
#print axioms P6.cone_orbit
#check P6.cone_invariant
#print axioms P6.cone_invariant
#check P6.cone_ray
#print axioms P6.cone_ray
#check P6.cone_section
#print axioms P6.cone_section
#check P6.ConeChart.image_eq
#print axioms P6.ConeChart.image_eq
#check P6.ConeChart.image_mem_nhdsWithin
#print axioms P6.ConeChart.image_mem_nhdsWithin
#check P6.ConeChart.invariant
#print axioms P6.ConeChart.invariant
#check P6.ConeChart.fiber
#print axioms P6.ConeChart.fiber
#check P6.ConeChart.isConvexChart
#print axioms P6.ConeChart.isConvexChart
#check P6.ConeChart.stabilizer
#print axioms P6.ConeChart.stabilizer
#check P6.ConeChart.link
#print axioms P6.ConeChart.link
#check P6.ConeChart.shrink
#print axioms P6.ConeChart.shrink
#check P6.ConeChart.from_open
#print axioms P6.ConeChart.from_open
#check P6.ConeChart.puncture
#print axioms P6.ConeChart.puncture
#check P6.ConeChart.removeOrbit
#print axioms P6.ConeChart.removeOrbit
#check P6.ConeChart.removeStratum
#print axioms P6.ConeChart.removeStratum