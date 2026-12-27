import TauCeti.Geometry.Manifold.LocalDiffeomorph.Section
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! P4. Assembly of a translated transverse disk around an entire compact orbit.
The center can also be (1/2,0) for use after the moment change of variable. -/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff

namespace P4

variable {S V X E F A B : Type*}
  [TopologicalSpace S] [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace A] [TopologicalSpace B]
  [ChartedSpace A S] [ChartedSpace B X]
  {I : ModelWithCorners ℝ E A} {J : ModelWithCorners ℝ F B}

abbrev cyl (S : Type*) (w : V) (r : ℝ) : Set (S × V) := univ ×ˢ Metric.ball w r

/-- Uniform injectivity and a smooth inverse after shrinking about the section.
No neighborhood of local invertibility and no uniform radius are inputs. -/
theorem assemble [Nonempty S] [CompactSpace S] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace S] [TopologicalSpace.PseudoMetrizableSpace X]
    {f : S × V → X} {w : V} {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ s : S, IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, V)) J ∞ f (s, w))
    (hinj : Injective fun s => f (s, w)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
    ∃ e : PartialDiffeomorph (I.prod 𝓘(ℝ, V)) J (S × V) X ∞,
      e.source = cyl S w r ∧ e.target = f '' cyl S w r ∧ ⇑e = f := by
  let i : S → S × V := fun s => (s, w)
  let O : Set (S × V) := {x | IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, V)) J ∞ f x}
  have hO : IsOpen O := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨e, hx, he⟩
    exact ⟨e.source, fun _ hy => ⟨e, hy, he⟩, e.open_source, hx⟩
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hfi : Continuous (f ∘ i) := continuous_iff_continuousAt.mpr fun s =>
    (hlocal s).contMDiffAt.continuousAt.comp (f := i) hi.continuousAt
  have hO' : IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, V)) J ∞ f O := fun x => x.property
  have hsub : range i ⊆ O := by
    rintro _ ⟨s, rfl⟩
    exact hlocal s
  obtain ⟨Φ, hΦ, hΦO, -, hf⟩ := hO'.exists_partialDiffeomorph_near_section
    hO hsub hi Prod.fst continuous_fst (fun _ => rfl)
    (hfi.isClosedEmbedding hinj).isEmbedding.isInducing
  have hsec : (univ : Set S) ×ˢ {w} ⊆ Φ.source := by
    rintro ⟨s,v⟩ ⟨_, (hv : v = w)⟩
    subst v
    exact hΦ ⟨s, rfl⟩
  obtain ⟨u, v, -, hv, hu, hw, huv⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton Φ.open_source hsec
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hw (mem_singleton w)))
  let r := min δ R
  have hinc : cyl S w r ⊆ Φ.source := fun _ hx =>
    huv ⟨hu hx.1, hball (Metric.ball_subset_ball (min_le_left δ R) hx.2)⟩
  have hsmall : IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, V)) J ∞ f (cyl S w r) :=
    fun x => hΦO (hinc x.property)
  have hmono : InjOn f (cyl S w r) := by
    rw [← hf]
    exact Φ.toPartialEquiv.injOn.mono hinc
  refine ⟨r, lt_min hδ hR, min_le_right _ _, hsmall.partialDiffeomorphOfInjOn
    (isOpen_univ.prod Metric.isOpen_ball) hmono, ?_, ?_, ?_⟩
  · exact IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  · exact IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  · exact IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _

variable {G H : Type*} [Group G] [Group S] [Group H]
  [MulAction G X] (split : G ≃* S × H) (σ : V → X)

def extend (x : S × V) : X := split.symm (x.1, 1) • σ x.2

def modelAct (rot : H → V → V) (g : G) (x : S × V) : S × V :=
  ((split g).1 * x.1, rot (split g).2 x.2)

omit [TopologicalSpace S] [TopologicalSpace X] [NormedSpace ℝ V] in
theorem equivariant {w : V} {R : ℝ} (rot : H → V → V)
    (heq : ∀ h v, v ∈ Metric.ball w R → σ (rot h v) = split.symm (1,h) • σ v)
    (g : G) {x : S × V} (hx : x ∈ cyl S w R) :
    extend split σ (modelAct split rot g x) = g • extend split σ x := by
  have h : split.symm ((split g).1 * x.1, 1) * split.symm (1, (split g).2) =
      g * split.symm (x.1, 1) := by
    apply split.injective
    simp [Prod.ext_iff]
  simp only [extend, modelAct, heq _ _ hx.2, ← mul_smul, h]

omit [TopologicalSpace S] [TopologicalSpace X] [NormedSpace ℝ V] [NormedAddCommGroup V] in
theorem section_injective {w : V}
    (hstab : ∀ g : G, g • σ w = σ w → (split g).1 = 1) :
    Injective fun s => extend split σ (s, w) := by
  intro s t h
  have hh : ((split.symm (t,1))⁻¹ * split.symm (s,1)) • σ w = σ w := by
    change split.symm (s,1) • σ w = split.symm (t,1) • σ w at h
    rw [mul_smul, h, inv_smul_smul]
  have eq : t⁻¹ * s = 1 := by simpa using hstab _ hh
  calc
    s = t * (t⁻¹ * s) := (mul_inv_cancel_left t s).symm
    _ = t := by rw [eq, mul_one]

def shift [ContMDiffMul I ∞ S] (s : S) : S ≃ₘ^∞⟮I,I⟯ S where
  toEquiv := Equiv.mulLeft s
  contMDiff_toFun := (contMDiff_const (c := s)).mul contMDiff_id
  contMDiff_invFun := (contMDiff_const (c := s⁻¹)).mul contMDiff_id

def translate (hs : ∀ g : G, ContMDiff J J ∞ (fun x : X => g • x)) (g : G) :
    X ≃ₘ^∞⟮J,J⟯ X where
  toEquiv :=
    { toFun := fun x => g • x
      invFun := fun x => g⁻¹ • x
      left_inv := fun _ => inv_smul_smul _ _
      right_inv := fun _ => smul_inv_smul _ _ }
  contMDiff_toFun := hs g
  contMDiff_invFun := hs g⁻¹

theorem propagate [ContMDiffMul I ∞ S] {w : V}
    (hs : ∀ g : G, ContMDiff J J ∞ (fun x : X => g • x))
    (hbase : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, V)) J ∞ (extend split σ) (1,w))
    (s : S) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, V)) J ∞ (extend split σ) (s,w) := by
  let L := (shift (I := I) s⁻¹).prodCongr (Diffeomorph.refl 𝓘(ℝ, V) V ∞)
  let T := translate hs (split.symm (s, 1))
  have hL : L (s,w) = (1,w) := Prod.ext (inv_mul_cancel s) rfl
  have h : T ∘ (extend split σ ∘ L) = extend split σ := by
    funext x
    change split.symm (s, 1) • split.symm (s⁻¹ * x.1, 1) • σ x.2 =
      split.symm (x.1, 1) • σ x.2
    rw [← mul_smul, ← map_mul]
    simp
  rw [← h]
  apply IsLocalDiffeomorphAt.comp _ _ _ (T.isLocalDiffeomorph _)
  apply IsLocalDiffeomorphAt.comp _ _ (L.isLocalDiffeomorph _) _
  rwa [hL]

/-- An output of the transverse construction. Source and target are open
by the type of e. Both compositions with the inverse reduce to the identity
there. Smoothness in both directions is part of PartialDiffeomorph. -/
structure IsTube (rot : H → V → V) (w : V) (r : ℝ)
    (e : PartialDiffeomorph (I.prod 𝓘(ℝ, V)) J (S × V) X ∞) : Prop where
  pos : 0 < r
  source : e.source = cyl S w r
  target : e.target = extend split σ '' cyl S w r
  forward : ⇑e = extend split σ
  orbit : range (fun g : G => g • σ w) ⊆ e.target
  stable : ∀ g, MapsTo (modelAct split rot g) e.source e.source
  equiv : ∀ g x, x ∈ e.source → e (modelAct split rot g x) = g • e x
  inv : ∀ g : G, MapsTo (fun x => g • x) e.target e.target
  inverse : ∀ (g : G) x, x ∈ e.target → e.symm (g • x) = modelAct split rot g (e.symm x)

/-- One base-point local inverse suffices. The group acts smoothly for
each fixed element. No freeness away from the section is required. -/
theorem tube [CompactSpace S] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace S] [TopologicalSpace.PseudoMetrizableSpace X]
    [ContMDiffMul I ∞ S] {w : V} {R : ℝ} (hR : 0 < R)
    (rot : H → V → V) (hrot : ∀ h v, dist (rot h v) w = dist v w)
    (heq : ∀ h v, v ∈ Metric.ball w R → σ (rot h v) = split.symm (1,h) • σ v)
    (hstab : ∀ g : G, g • σ w = σ w → (split g).1 = 1)
    (hs : ∀ g : G, ContMDiff J J ∞ (fun x : X => g • x))
    (hbase : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, V)) J ∞ (extend split σ) (1,w)) :
    ∃ r : ℝ, r ≤ R ∧
      ∃ e : PartialDiffeomorph (I.prod 𝓘(ℝ, V)) J (S × V) X ∞,
        IsTube split σ rot w r e := by
  obtain ⟨r, hr, hrR, e, hsrc, htgt, hf⟩ := assemble hR
    (propagate split σ hs hbase) (section_injective split σ hstab)
  have hstable (g : G) : MapsTo (modelAct split rot g) e.source e.source := by
    rw [hsrc]
    intro x hx
    exact ⟨mem_univ _, Metric.mem_ball.mpr (by
      change dist (rot (split g).2 x.2) w < r
      rw [hrot]
      exact Metric.mem_ball.mp hx.2)⟩
  have hact (g : G) (x : S × V) (hx : x ∈ e.source) :
      e (modelAct split rot g x) = g • e x := by
    rw [hf]
    rw [hsrc] at hx
    exact equivariant split σ rot heq g ⟨hx.1, Metric.ball_subset_ball hrR hx.2⟩
  have hinv (g : G) (x : X) (hx : x ∈ e.target) :
      g • x ∈ e.target ∧ e.symm (g • x) = modelAct split rot g (e.symm x) := by
    have hmem := hstable g (e.map_target hx)
    have h : e (modelAct split rot g (e.symm x)) = g • x :=
      (hact _ _ (e.map_target hx)).trans (congrArg _ (e.right_inv hx))
    rw [← h]
    exact ⟨e.map_source hmem, e.left_inv hmem⟩
  refine ⟨r, hrR, e, hr, hsrc, htgt, hf, ?_, hstable, hact,
    fun g x hx => (hinv g x hx).1, fun g x hx => (hinv g x hx).2⟩
  rintro _ ⟨g, rfl⟩
  apply (hinv g (σ w) _).1
  rw [htgt]
  exact ⟨(1,w), ⟨mem_univ _, Metric.mem_ball_self hr⟩, by
    change split.symm 1 • σ w = σ w
    rw [map_one, one_smul]⟩

end P4

#check IsLocalDiffeomorphOn.exists_partialDiffeomorph_near_section
#print axioms IsLocalDiffeomorphOn.exists_partialDiffeomorph_near_section
#check IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
#print axioms IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
#check generalized_tube_lemma
#print axioms generalized_tube_lemma
#print P4.IsTube
#check P4.assemble
#print axioms P4.assemble
#check P4.equivariant
#print axioms P4.equivariant
#check P4.section_injective
#print axioms P4.section_injective
#check P4.propagate
#print axioms P4.propagate
#check P4.tube
#print axioms P4.tube
