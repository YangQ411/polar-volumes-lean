import TubeCone
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-! P5. Simultaneous normalization on a transverse disk by an equivariant
smooth inverse. The construction uses the two complex vectors themselves,
including where either or both vanish. The real coordinate is the first
moment, with no requirement on the remaining entries of its derivative. -/
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology P4
open scoped Manifold ContDiff

namespace P5

abbrev base (a : ℝ) : D := (a, 0)
abbrev radial (μ : D → P6.Values) : D → ℝ := fun v => (μ v).1

/-- The factor identities are local. There is no assumption on values or
smoothness outside the given disk. The case of exact quadratics has c=d=1. -/
structure Factors (μ : D → P6.Values) (a R : ℝ) (c d : D → ℝ) : Prop where
  pos : 0 < R
  level : radial μ (base a) = 1/2
  derivative : fderiv ℝ (radial μ) (base a) (1,0) = 1
  smooth : ContDiffOn ℝ ∞ (radial μ) (Metric.ball (base a) R)
  smooth₁ : ContDiffOn ℝ ∞ c (Metric.ball (base a) R)
  smooth₂ : ContDiffOn ℝ ∞ d (Metric.ball (base a) R)
  pos₁ : ∀ v ∈ Metric.ball (base a) R, 0 < c v
  pos₂ : ∀ v ∈ Metric.ball (base a) R, 0 < d v
  axis₁ : ∀ v ∈ Metric.ball (base a) R, (μ v).2.1 = P6.energy v.2.1 * c v
  axis₂ : ∀ v ∈ Metric.ball (base a) R, (μ v).2.2 = P6.energy v.2.2 * d v

def change (μ : D → P6.Values) (c d : D → ℝ) (v : D) : D :=
  (radial μ v, Real.sqrt (c v) • v.2.1, Real.sqrt (d v) • v.2.2)

theorem scale_energy (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    P6.energy (Real.sqrt x • z) = P6.energy z * x := by
  rw [P6.energy, P6.energy, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hx]
  ring

/-- Even if a factor is given only through a product identity, equivariance
of the scaled vector holds everywhere, by treating the zero vector directly. -/
theorem scale_rotate (z : ℂ) (u : Circle) {x y : ℝ}
    (h : P6.energy ((u : ℂ) * z) * x = P6.energy z * y) :
    Real.sqrt x • ((u : ℂ) * z) = (u : ℂ) * (Real.sqrt y • z) := by
  by_cases hz : z = 0
  · simp [hz]
  have hp : 0 < P6.energy z := by unfold P6.energy; positivity
  rw [show P6.energy ((u : ℂ) * z) = P6.energy z by simp [P6.energy]] at h
  rw [mul_left_cancel₀ hp.ne' h, mul_smul_comm]

variable {μ : D → P6.Values} {a R : ℝ} {c d : D → ℝ}

theorem rot_mem {v : D} (h : Circle × Circle) (hv : v ∈ Metric.ball (base a) R) :
    rot h v ∈ Metric.ball (base a) R := by
  rw [Metric.mem_ball, base, rot_dist]
  exact hv

namespace Factors

variable (H : Factors μ a R c d)
include H

theorem at_base : change μ c d (base a) = P4.center := by
  exact Prod.ext H.level (Prod.ext (smul_zero _) (smul_zero _))

theorem normal {v : D} (hv : v ∈ Metric.ball (base a) R) :
    μ v = values (change μ c d v) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact (H.axis₁ v hv).trans (scale_energy _ (H.pos₁ v hv).le).symm
  · exact (H.axis₂ v hv).trans (scale_energy _ (H.pos₂ v hv).le).symm

theorem equiv {v : D} (h : Circle × Circle) (hv : v ∈ Metric.ball (base a) R)
    (hi : μ (rot h v) = μ v) :
    change μ c d (rot h v) = rot h (change μ c d v) := by
  have hr := rot_mem h hv
  refine Prod.ext (congrArg (fun y : P6.Values => y.1) hi) (Prod.ext (scale_rotate v.2.1 h.1 ?_)
    (scale_rotate v.2.2 h.2 ?_))
  · exact (H.axis₁ _ hr).symm.trans ((congrArg (fun y : P6.Values => y.2.1) hi).trans
      (H.axis₁ _ hv))
  · exact (H.axis₂ _ hr).symm.trans ((congrArg (fun y : P6.Values => y.2.2) hi).trans
      (H.axis₂ _ hv))

theorem change_smooth : ContDiffOn ℝ ∞ (change μ c d) (Metric.ball (base a) R) :=
  H.smooth.prodMk (((H.smooth₁.sqrt (fun v hv => (H.pos₁ v hv).ne')).smul
      (contDiff_snd.fst.contDiffOn)).prodMk
    ((H.smooth₂.sqrt (fun v hv => (H.pos₂ v hv).ne')).smul
      (contDiff_snd.snd.contDiffOn)))

theorem change_deriv (v : D) :
    fderiv ℝ (change μ c d) (base a) v =
    (fderiv ℝ (radial μ) (base a) v, Real.sqrt (c (base a)) • v.2.1,
      Real.sqrt (d (base a)) • v.2.2) := by
  have hb := Metric.mem_ball_self (x := base a) H.pos
  have hn := Metric.isOpen_ball.mem_nhds hb
  have hf := ((H.smooth.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hc := (((H.smooth₁.contDiffAt hn).sqrt (H.pos₁ _ hb).ne').differentiableAt
    (by simp)).hasFDerivAt
  have hd := (((H.smooth₂.contDiffAt hn).sqrt (H.pos₂ _ hb).ne').differentiableAt
    (by simp)).hasFDerivAt
  let L := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ Z)
  let M := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ Z)
  have he := hf.prodMk ((hc.smul L.hasFDerivAt).prodMk (hd.smul M.hasFDerivAt))
  rw [show fderiv ℝ (change μ c d) (base a) = _ from he.fderiv]
  simp [L, M, base]

theorem change_injective : Injective (fderiv ℝ (change μ c d) (base a)) := by
  have hb := Metric.mem_ball_self (x := base a) H.pos
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (change μ c d) (base a)).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨t,u,w⟩ h
  change fderiv ℝ (change μ c d) (base a) (t,u,w) = 0 at h
  rw [H.change_deriv] at h
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  have hu := (smul_eq_zero.mp h.2.1).resolve_left (Real.sqrt_pos.2 (H.pos₁ _ hb)).ne'
  have hw := (smul_eq_zero.mp h.2.2).resolve_left (Real.sqrt_pos.2 (H.pos₂ _ hb)).ne'
  have ht := h.1
  rw [hu, hw, show ((t, (0:ℂ), (0:ℂ)) : D) = t • ((1,0) : D) by simp [Prod.smul_mk],
    map_smul, H.derivative, smul_eq_mul, mul_one] at ht
  rw [ht, hu, hw]
  rfl


theorem open_inverse :
    ∃ e : OpenPartialHomeomorph D D, ⇑e = change μ c d ∧ base a ∈ e.source ∧
      e.source ⊆ Metric.ball (base a) R ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let L := (fderiv ℝ (change μ c d) (base a)).toLinearMap
  let A := (L.linearEquivOfInjective H.change_injective rfl).toContinuousLinearEquiv
  have hA : (A : D →L[ℝ] D) = fderiv ℝ (change μ c d) (base a) :=
    ContinuousLinearMap.ext fun w =>
      LinearMap.linearEquivOfInjective_apply (f := L) H.change_injective rfl w
  exact TauCeti.ContDiffOn.exists_openPartialHomeomorph H.change_smooth
    Metric.isOpen_ball (Metric.mem_ball_self H.pos) (by simp) hA

end Factors

abbrev DiskMap := PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D D ∞

/-- The map e takes normalized coordinates back into the original disk.
The radii and the open image are outputs. -/
structure IsStraight (μ : D → P6.Values) (a R : ℝ) (c d : D → ℝ)
    (r : ℝ) (e : DiskMap) : Prop where
  pos : 0 < r
  le : r ≤ R
  small : r < 1/2
  source : e.source = Metric.ball P4.center r
  target : e.target ⊆ Metric.ball (base a) R
  formula : ⇑e.symm = change μ c d
  start : e P4.center = base a
  equiv : ∀ h v, v ∈ e.source → e (rot h v) = rot h (e v)
  moments : ∀ v ∈ e.source, μ (e v) = values v
  axes : ∀ v ∈ e.source, ((e v).2.1 = 0 ↔ v.2.1 = 0) ∧ ((e v).2.2 = 0 ↔ v.2.2 = 0)

/-- Shrink both sides, first inside the injectivity neighborhood and then
inside its image. This allows the same target ball for every rotation. -/
theorem Factors.straighten (H : Factors μ a R c d)
    (hi : ∀ h v, v ∈ Metric.ball (base a) R → μ (rot h v) = μ v) :
    ∃ r e, IsStraight μ a R c d r e := by
  obtain ⟨p, hp, hb, hsub, hs⟩ := H.open_inverse
  have hp0 : p (base a) = P4.center := by rw [hp, H.at_base]
  have ht : P4.center ∈ p.target := hp0 ▸ p.map_source hb
  have hinv : p.symm P4.center = base a := by rw [← hp0, p.left_inv hb]
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.mp (p.open_source.mem_nhds hb)
  have hsml : p.symm ⁻¹' Metric.ball (base a) δ ∈ 𝓝 P4.center :=
    (p.continuousAt_symm ht).preimage_mem_nhds (hinv.symm ▸ Metric.ball_mem_nhds _ hδ)
  obtain ⟨ε, hε, hv⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (p.open_target.mem_nhds ht) hsml)
  let r := min ε (min R (1/4))
  have hr : 0 < r := lt_min hε (lt_min H.pos (by norm_num))
  have hsmall : Metric.ball P4.center r ⊆ p.target ∩ p.symm ⁻¹' Metric.ball (base a) δ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hv
  let q := p.symm.restrOpen (Metric.ball P4.center r) Metric.isOpen_ball
  have hq : q.source = Metric.ball P4.center r := by
    rw [show q.source = _ from p.symm.restrOpen_source _ Metric.isOpen_ball]
    exact inter_eq_right.mpr (fun _ hx => (hsmall hx).1)
  have hqt : q.target ⊆ p.source := fun _ hx => hx.1
  have hfs : ContDiffOn ℝ ∞ p p.source := hp.symm ▸ H.change_smooth.mono hsub
  let e : DiskMap := {
    toPartialEquiv := q.toPartialEquiv
    open_source := q.open_source
    open_target := q.open_target
    contMDiffOn_toFun := (hs.mono (show q.source ⊆ p.target from fun _ hx => hx.1)).contMDiffOn
    contMDiffOn_invFun := (hfs.mono hqt).contMDiffOn }
  have hid (v : D) (hv : v ∈ q.source) : change μ c d (p.symm v) = v := by
    rw [← hp, p.right_inv hv.1]
  refine ⟨r, e, hr, le_trans (min_le_right _ _) (min_le_left _ _),
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num),
    hq, hqt.trans hsub, hp, hinv, ?_, ?_, ?_⟩
  · intro h v hx
    change v ∈ q.source at hx
    have hx' := hsmall (hq ▸ hx)
    have hrot : rot h (p.symm v) ∈ p.source := hu (rot_mem h hx'.2)
    have hy := hsub (hu hx'.2)
    have heq : p (rot h (p.symm v)) = rot h v := by
      rw [hp, H.equiv h hy (hi h _ hy), hid v hx]
    change p.symm (rot h v) = rot h (p.symm v)
    rw [← heq, p.left_inv hrot]
  · intro v hx
    have hy := hsub (hqt (q.map_source hx))
    exact (H.normal hy).trans (congrArg values (hid v hx))
  · intro v hx
    have hy : p.symm v ∈ Metric.ball (base a) R := hsub (hqt (q.map_source hx))
    have hx₁ : Real.sqrt (c (p.symm v)) • (p.symm v).2.1 = v.2.1 :=
      congrArg (fun z : D => z.2.1) (hid v hx)
    have hx₂ : Real.sqrt (d (p.symm v)) • (p.symm v).2.2 = v.2.2 :=
      congrArg (fun z : D => z.2.2) (hid v hx)
    rw [← hx₁, ← hx₂, smul_eq_zero, smul_eq_zero,
      or_iff_right (Real.sqrt_pos.2 (H.pos₁ _ hy)).ne',
      or_iff_right (Real.sqrt_pos.2 (H.pos₂ _ hy)).ne']
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Carry the inverse on the disk along the full complementary circle. -/
def withCircle (e : DiskMap) : PartialDiffeomorph model model (Circle × D) (Circle × D) ∞ where
  toPartialEquiv := (PartialEquiv.refl Circle).prod e.toPartialEquiv
  open_source := isOpen_univ.prod e.open_source
  open_target := isOpen_univ.prod e.open_target
  contMDiffOn_toFun := contMDiff_fst.contMDiffOn.prodMk
    (e.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2))
  contMDiffOn_invFun := contMDiff_fst.contMDiffOn.prodMk
    (e.symm.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2))

variable {G Y E A : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
  [ChartedSpace A Y] {I : ModelWithCorners ℝ E A}
  [Group G] [MulAction G Y]
  {split : G ≃* P6.Tor} {σ : D → Y} {ν : Y → P6.Values}

theorem IsStraight.transverse {r : ℝ} {e : DiskMap} (h : IsStraight μ a R c d r e)
    (hbase : IsLocalDiffeomorphAt model I ∞ (P4.extend split σ) (1,base a)) :
    IsLocalDiffeomorphAt model I ∞ (P4.extend split (σ ∘ e)) (1,P4.center) := by
  have hx : P4.center ∈ e.source := by rw [h.source]; exact Metric.mem_ball_self h.pos
  have hmem : ((1,P4.center) : Circle × D) ∈ (withCircle e).source := ⟨mem_univ _, hx⟩
  have he : withCircle e (1,P4.center) = (1,base a) := Prod.ext rfl h.start
  exact IsLocalDiffeomorphAt.comp _ _
    ((withCircle e).isLocalDiffeomorphAt _ _ _ hmem)
    (show IsLocalDiffeomorphAt model I ∞ (P4.extend split σ)
      (withCircle e (1,P4.center)) by rwa [he])

/-- Simultaneously straighten all three moments and assemble a tube with
the exact P6 cone chart. The only local diffeomorphism input is for the
unstraightened transverse map at the one base point. -/
theorem Factors.cone (H : Factors (ν ∘ σ) a R c d)
    [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    (heq : ∀ h v, v ∈ Metric.ball (base a) R → σ (rot h v) = split.symm (1,h) • σ v)
    (hstab : ∀ g : G, g • σ (base a) = σ (base a) → (split g).1 = 1)
    (hs : ∀ g : G, ContMDiff I I ∞ (fun y : Y => g • y))
    (hbase : IsLocalDiffeomorphAt model I ∞ (P4.extend split σ) (1,base a))
    (hinv : ∀ (g : G) y, ν (g • y) = ν y) :
    ∃ ρ e, IsStraight (ν ∘ σ) a R c d ρ e ∧ ∃ r : ℝ, r ≤ ρ ∧
      ∃ (f : PartialDiffeomorph model I (Circle × D) Y ∞)
        (k : P6.ConeChart (fun (g : G) (y : Y) => g • y) ν
          (Metric.ball (1/2 : ℝ) r) (r^2/2)),
        IsTube split (σ ∘ e) rot P4.center r f ∧ k.e.source = f.target ∧
        k.split = split ∧ ⇑k.e = P6.ConeChart.rearrange.symm ∘ f.symm ∧
        TauCeti.IsConvexChart ν f.target ∧
        ∀ y ∈ f.target, f.target ∩ ν ⁻¹' {ν y} = range (fun g : G => g • y) := by
  obtain ⟨ρ,e,h⟩ := H.straighten (fun g v hv => by
    rw [comp_apply, heq g v hv, hinv, comp_apply])
  refine ⟨ρ,e,h, P4.cone h.pos ?_ ?_ hs (h.transverse hbase) ?_ hinv⟩
  · intro g v hv
    rw [← h.source] at hv
    rw [comp_apply, h.equiv g v hv, heq g _ (h.target (e.map_source hv)), comp_apply]
  · intro g hg
    rw [comp_apply, h.start] at hg
    exact hstab g hg
  · intro v hv
    rw [← h.source] at hv
    exact h.moments v hv

end P5

#print P5.Factors
#print P5.IsStraight
#check TauCeti.ContDiffOn.exists_openPartialHomeomorph
#print axioms TauCeti.ContDiffOn.exists_openPartialHomeomorph
#check P5.scale_energy
#print axioms P5.scale_energy
#check P5.scale_rotate
#print axioms P5.scale_rotate
#check P5.rot_mem
#print axioms P5.rot_mem
#check P5.Factors.at_base
#print axioms P5.Factors.at_base
#check P5.Factors.normal
#print axioms P5.Factors.normal
#check P5.Factors.equiv
#print axioms P5.Factors.equiv
#check P5.Factors.change_smooth
#print axioms P5.Factors.change_smooth
#check P5.Factors.change_deriv
#print axioms P5.Factors.change_deriv
#check P5.Factors.change_injective
#print axioms P5.Factors.change_injective
#check P5.Factors.open_inverse
#print axioms P5.Factors.open_inverse
#check P5.Factors.straighten
#print axioms P5.Factors.straighten
#check P5.withCircle
#print axioms P5.withCircle
#check P5.IsStraight.transverse
#print axioms P5.IsStraight.transverse
#check P5.Factors.cone
#print axioms P5.Factors.cone
