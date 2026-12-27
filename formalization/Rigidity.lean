import BOrbit
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Filter Topology
namespace P3
variable {G X E : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def loc (c : OpenPartialHomeomorph X E) (h : G) (x : E) := c (h • c.symm x)

/-- Only C¹ action regularity at fixed pairs in the given atlas is needed. -/
structure Atlas (G X E : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : X → OpenPartialHomeomorph X E
  mem : ∀ p, p ∈ (c p).source
  diff : ∀ p (h : G), h • p = p → ∀ᶠ t : E × G in 𝓝 (c p p,h),
    DifferentiableAt ℝ (loc (c p) t.2) t.1
  joint : ∀ p (h : G), h • p = p →
    ContinuousAt (fun t : E × G => fderiv ℝ (loc (c p) t.2) t.1) (c p p,h)

theorem displacement {x y z : E}
    (h : ‖z - y - (y - x)‖ ≤ (1/2 : ℝ) * ‖y - x‖)
    (hm : ‖z - x‖ ≤ ‖y - x‖) : y = x := by
  have h' := norm_sub_le (z-x) (z-y-(y-x))
  rw [show z-x-(z-y-(y-x)) = y-x+(y-x) by abel, ← two_smul ℝ,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h'
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

def jet (A : Atlas G X E) (p : X) (h : G) := fderiv ℝ (loc (A.c p) h) (A.c p p)

theorem compact_fixed_germ (A : Atlas G X E) (K : Set G) (ck : IsCompact K)
    (sq : ∀ h ∈ K, h*h ∈ K) (p : X)
    (fix : ∀ h ∈ K, h • p = p) (triv : ∀ h ∈ K, jet A p h = 1) :
    ∀ᶠ y in 𝓝 p, ∀ h ∈ K, h • y = y := by
  let c := A.c p
  have cp : p ∈ c.source := A.mem p
  have ed : ∀ᶠ x in 𝓝 (c p), ∀ h ∈ K, DifferentiableAt ℝ (loc c h) x ∧
      ‖fderiv ℝ (loc c h) x - 1‖ ≤ (1/2 : ℝ) := by
    apply ck.eventually_forall_of_forall_eventually
    intro h hk
    have jt : ContinuousAt (fun t : E × G => ‖fderiv ℝ (loc c t.2) t.1 - 1‖) (c p,h) :=
      ((A.joint p h (fix h hk)).sub continuousAt_const).norm
    have z : ‖fderiv ℝ (loc c h) (c p) - 1‖ < (1/2 : ℝ) := by
      change ‖jet A p h - 1‖ < _
      rw [triv h hk, sub_self, norm_zero]
      norm_num
    filter_upwards [A.diff p h (fix h hk), jt.eventually (gt_mem_nhds z)] with t ht hu
    exact ⟨ht,le_of_lt hu⟩
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp ed
  let U := c.source ∩ c ⁻¹' Metric.ball (c p) r
  have op : IsOpen U := c.isOpen_inter_preimage Metric.isOpen_ball
  have pu : p ∈ U := ⟨cp,Metric.mem_ball_self hr⟩
  have near : ∀ᶠ y in 𝓝 p, ∀ h ∈ K, h • y ∈ U := by
    apply ck.eventually_forall_of_forall_eventually
    intro h hk
    exact (continuous_snd.smul continuous_fst).continuousAt
      (op.mem_nhds (show h • p ∈ U by rw [fix h hk]; exact pu))
  filter_upwards [near, op.mem_nhds pu] with y ny hy
  intro g hg
  have co : ContinuousOn (fun h : G => ‖c (h • y) - c y‖) K :=
    ((c.continuousOn.comp ((continuous_id.smul continuous_const).continuousOn)
      (fun h hh => (ny h hh).1)).sub continuousOn_const).norm
  obtain ⟨h,hk,hm⟩ := ck.exists_isMaxOn ⟨g,hg⟩ co
  have bound := (convex_ball (c p) r).norm_image_sub_le_of_norm_fderiv_le'
    (f := loc c h) (φ := (1 : E →L[ℝ] E)) (C := (1/2:ℝ))
    (fun x hx => (hd hx h hk).1) (fun x hx => (hd hx h hk).2)
    (show c y ∈ Metric.ball (c p) r from hy.2)
    (show c (h • y) ∈ Metric.ball (c p) r from (ny h hk).2)
  simp only [loc,c.left_inv hy.1,c.left_inv (ny h hk).1,one_apply_eq_self,
    ← mul_smul] at bound
  have eq' : c (h • y) = c y := displacement bound (hm (sq h hk))
  have le : ‖c (g • y) - c y‖ ≤ ‖c (h • y) - c y‖ := hm hg
  rw [eq', sub_self,norm_zero] at le
  exact c.injOn (ny g hg).1 hy.1 (sub_eq_zero.mp (norm_le_zero_iff.mp le))


variable [T2Space X] [ConnectedSpace X]

theorem compact_rigidity (A : Atlas G X E) (K : Set G) (ck : IsCompact K)
    (sq : ∀ h ∈ K, h*h ∈ K) (p : X)
    (fix : ∀ h ∈ K, h • p = p) (triv : ∀ h ∈ K, jet A p h = 1) :
    ∀ h ∈ K, ∀ x : X, h • x = x := by
  let F := {x : X | ∀ h ∈ K, h • x = x}
  have op : p ∈ interior F := mem_interior_iff_mem_nhds.mpr
    (compact_fixed_germ A K ck sq p fix triv)
  have cl : IsClosed (interior F) := by
    apply isClosed_of_closure_subset
    intro q hq
    have fq (h : G) (hh : h ∈ K) : h • q = q := by
      exact closure_minimal (fun y hy => (interior_subset hy : y ∈ F) h hh)
        (isClosed_eq (continuous_const.smul continuous_id) continuous_id) hq
    apply mem_interior_iff_mem_nhds.mpr
    refine compact_fixed_germ A K ck sq q fq ?_
    intro h hh
    let c := A.c q
    have cq : q ∈ c.source := A.mem q
    have ct : ContinuousAt (fun x => fderiv ℝ (loc c h) (c x)) q :=
      (A.joint q h (fq h hh)).comp (f := fun x => (c x,h)) ((c.continuousAt cq).prodMk continuousAt_const)
    by_contra ne
    have bad : ∀ᶠ y in 𝓝 q, fderiv ℝ (loc c h) (c y) ≠ 1 :=
      ct.eventually (isOpen_ne.mem_nhds ne)
    obtain ⟨y,hy,hn,hs⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually
      (bad.and (c.open_source.eventually_mem cq))).exists
    apply hn
    have eq : loc c h =ᶠ[𝓝 (c y)] id := by
      have ht := c.map_source hs
      have cy : c.symm (c y) ∈ interior F := by rwa [c.left_inv hs]
      filter_upwards [c.open_target.eventually_mem ht,
        (c.continuousAt_symm ht).eventually (isOpen_interior.eventually_mem cy)] with v hv hw
      unfold loc
      rw [(interior_subset hw : c.symm v ∈ F) h hh, c.right_inv hv]
      rfl
    rw [eq.fderiv_eq, fderiv_id]
    rfl
  have tot := IsClopen.eq_univ ⟨cl,isOpen_interior⟩ (show (interior F).Nonempty from ⟨p,op⟩)
  exact fun h hh x => (interior_subset (show x ∈ interior F by rw [tot]; trivial) : x ∈ F) h hh


variable [CompactSpace G] [FaithfulSMul G X]
open MulAction
theorem compactStab (p : X) : IsCompact (stabilizer G p : Set G) := by
  change IsCompact {g : G | g • p = p}
  exact (isClosed_eq (continuous_id.smul continuous_const) continuous_const).isCompact

theorem jet_faithful (A : Atlas G X E) (p : X)
    (sq : ∀ h : stabilizer G p, jet A p h.val = 1 → jet A p (h.val*h.val) = 1)
    (h : stabilizer G p) (he : jet A p h.val = 1) : h = 1 := by
  letI : CompactSpace (stabilizer G p) := isCompact_iff_compactSpace.mp (compactStab (G:=G) p)
  let S := {k : stabilizer G p | jet A p k.val = 1}
  have co : Continuous (fun k : stabilizer G p => jet A p k.val) := by
    rw [continuous_iff_continuousAt]
    intro k
    exact (A.joint p k.val k.property).comp (f := fun z : stabilizer G p => (A.c p p,z.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  have cs : IsCompact S := (isClosed_eq co continuous_const).isCompact
  have ch := cs.image continuous_subtype_val
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α := X)
  intro x
  change h.val • x = (1 : G) • x
  rw [one_smul]
  refine compact_rigidity A _ ch ?_ p ?_ ?_ h.val ⟨h,he,rfl⟩ x
  · rintro _ ⟨k,hk,rfl⟩
    exact ⟨k*k, sq k hk, rfl⟩
  · rintro _ ⟨k,_,rfl⟩
    exact k.property
  · rintro _ ⟨k,hk,rfl⟩
    exact hk

#check jet_faithful
#print axioms jet_faithful
end P3
