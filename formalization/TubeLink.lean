import Tube
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! P4. Restrict the smooth tube to the normalized level.
Both models carry the actual Lie group charts on Circle. -/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace P4

abbrev Z := ℂ × ℂ
abbrev D := ℝ × Z
abbrev center : D := (1/2, 0)
abbrev model := (𝓡 1).prod 𝓘(ℝ, D)
abbrev linkModel := (𝓡 1).prod 𝓘(ℝ, Z)

def rot (h : Circle × Circle) (v : D) : D :=
  (v.1, (h.1 : ℂ) * v.2.1, (h.2 : ℂ) * v.2.2)

theorem rot_dist (h : Circle × Circle) (v : D) (a : ℝ) :
    dist (rot h v) (a, (0 : Z)) = dist v (a, (0 : Z)) := by
  simp [rot, Prod.dist_eq, dist_zero_right, Prod.norm_def]

def insertLevel (p : Circle × Z) : Circle × D := (p.1, 1/2, p.2)
def dropLevel (p : Circle × D) : Circle × Z := (p.1, p.2.2)

theorem smooth_insert : ContMDiff linkModel model ∞ insertLevel :=
  contMDiff_fst.prodMk (contMDiff_const.prodMk_space contMDiff_snd)

theorem smooth_drop : ContMDiff model linkModel ∞ dropLevel :=
  contMDiff_fst.prodMk (contDiff_snd.contMDiff.comp contMDiff_snd)

theorem mem_cyl {p : Circle × D} {r : ℝ} :
    p ∈ cyl Circle center r ↔
    p.2.1 ∈ Metric.ball (1/2 : ℝ) r ∧ p.2.2 ∈ Metric.ball (0 : Z) r := by
  simp [cyl, Metric.mem_ball, center, Prod.dist_eq, max_lt_iff]

variable {Y X E F A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace A] [TopologicalSpace B]
  [ChartedSpace A Y] [ChartedSpace B X]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}

/-- Use the actual inclusion of the link and the radial projection to
identify the slice. Only the inverse at the level, not off the level, is needed. -/
theorem smooth_link {r : ℝ} (hr : 0 < r)
    (e : PartialDiffeomorph model I (Circle × D) Y ∞)
    (he : e.source = cyl Circle center r)
    (i : X → Y) (pr : Y → X)
    (hi : ContMDiff J I ∞ i) (hp : ContMDiff I J ∞ pr)
    (hleft : LeftInverse pr i)
    (hlevel : ∀ x, i x ∈ e.target → (e.symm (i x)).2.1 = 1/2)
    (hright : ∀ y ∈ e.target, (e.symm y).2.1 = 1/2 → i (pr y) = y) :
    ∃ d : PartialDiffeomorph linkModel J (Circle × Z) X ∞,
      d.source = cyl Circle 0 r ∧ d.target = i ⁻¹' e.target ∧
      ⇑d = pr ∘ e ∘ insertLevel ∧ ⇑d.symm = dropLevel ∘ e.symm ∘ i := by
  have hmaps : MapsTo insertLevel (cyl Circle 0 r) e.source := by
    rw [he]
    exact fun p h => mem_cyl.mpr ⟨Metric.mem_ball_self hr, h.2⟩
  have hfor : ∀ p ∈ cyl Circle 0 r, i (pr (e (insertLevel p))) = e (insertLevel p) := by
    intro p h
    apply hright _ (e.map_source (hmaps h))
    have h' : e.symm (e (insertLevel p)) = insertLevel p := e.left_inv (hmaps h)
    rw [h']
    rfl
  have hback : MapsTo (dropLevel ∘ e.symm ∘ i) (i ⁻¹' e.target) (cyl Circle 0 r) := by
    intro x h
    have hx : e.symm (i x) ∈ e.source := e.map_target h
    rw [he] at hx
    exact ⟨mem_univ _, (mem_cyl.mp hx).2⟩
  let d : PartialDiffeomorph linkModel J (Circle × Z) X ∞ := {
    toFun := pr ∘ e ∘ insertLevel
    invFun := dropLevel ∘ e.symm ∘ i
    source := cyl Circle 0 r
    target := i ⁻¹' e.target
    map_source' := by
      intro p h
      change i (pr (e (insertLevel p))) ∈ e.target
      rw [hfor p h]
      exact e.map_source (hmaps h)
    map_target' := hback
    left_inv' := by
      intro p h
      change dropLevel (e.symm (i (pr (e (insertLevel p))))) = p
      have h' : e.symm (e (insertLevel p)) = insertLevel p := e.left_inv (hmaps h)
      rw [hfor p h, h']
      rfl
    right_inv' := by
      intro x h
      have h' : insertLevel (dropLevel (e.symm (i x))) = e.symm (i x) :=
        Prod.ext rfl (Prod.ext (hlevel x h).symm rfl)
      change pr (e (insertLevel (dropLevel (e.symm (i x))))) = x
      rw [h', show e (e.symm (i x)) = i x from e.right_inv h, hleft x]
    open_source := isOpen_univ.prod Metric.isOpen_ball
    open_target := e.open_target.preimage hi.continuous
    contMDiffOn_toFun := hp.comp_contMDiffOn
      (e.contMDiffOn.comp smooth_insert.contMDiffOn hmaps)
    contMDiffOn_invFun := smooth_drop.comp_contMDiffOn
      (e.symm.contMDiffOn.comp hi.contMDiffOn (fun _ hx => hx)) }
  exact ⟨d, rfl, rfl, rfl, rfl⟩
end P4

#synth ContMDiffMul (𝓡 1) ∞ Circle
#check P4.rot_dist
#print axioms P4.rot_dist
#check P4.smooth_insert
#print axioms P4.smooth_insert
#check P4.smooth_drop
#print axioms P4.smooth_drop
#check P4.mem_cyl
#print axioms P4.mem_cyl
#check P4.smooth_link
#print axioms P4.smooth_link
