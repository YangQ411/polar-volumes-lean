import Geo.Rank

noncomputable section
open Set P2B P3A Module Submodule Filter Topology
namespace Geo
open P3
variable {X V : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [MulAction T X] [ContinuousSMul T X] [FaithfulSMul T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

namespace Base
variable (d : Base X V)

set_option maxHeartbeats 2000000

theorem real_split (h : d.isotropic) {x y : V}
    (hx : x ∈ LinearMap.range d.v) (hy : y ∈ LinearMap.range d.v)
    (eq : x + Complex.I • y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have hi := h v u
  rw [eq_neg_of_add_eq_zero_left eq,inner_neg_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at hi
  change (-(Complex.I * ((‖d.v v‖:ℂ)^2))).im = 0 at hi
  rw [← Complex.ofReal_pow,Complex.neg_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re] at hi
  have hz : d.v v = 0 := by simpa using hi
  exact ⟨by simpa [hz] using eq,hz⟩

theorem mem_span (x : V) (hx : x ∈ d.L) :
    ∃ u v, x = d.v u + Complex.I • d.v v := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨u,0,by simp⟩
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,v,rfl⟩ := hx
    obtain ⟨a,b,rfl⟩ := hy
    exact ⟨u+a,v+b,by simp only [map_add,smul_add]; abel⟩
  | smul c x _ hx =>
    obtain ⟨u,v,rfl⟩ := hx
    refine ⟨c.re • u - c.im • v,c.im • u + c.re • v,?_⟩
    have cast (s : ℝ) (v : V) : (s : ℂ) • v = s • v := algebraMap_smul ℂ s v
    simp only [map_sub,map_add,map_smul,← cast,smul_add,smul_smul]
    conv_lhs =>
      lhs
      rw [show c = (c.re:ℂ) + Complex.I * c.im from by rw [mul_comm,Complex.re_add_im]]
    rw [show c * Complex.I = -(c.im:ℂ) + Complex.I * c.re by apply Complex.ext <;> simp]
    simp only [add_smul,neg_smul]
    abel

theorem transverse_dim (h : d.isotropic) : finrank ℂ d.W = finrank ℝ d.K := by
  let R := LinearMap.range d.v
  have incl (x : R) : (x : V) ∈ d.L := Submodule.subset_span x.property
  let f : R × R →ₗ[ℝ] d.L :=
    { toFun := fun p => ⟨(p.1 : V) + Complex.I • (p.2 : V),
        d.L.add_mem (incl p.1) (d.L.smul_mem _ (incl p.2))⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,smul_add]
        abel
      map_smul' := by
        intro r p
        apply Subtype.ext
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
          RingHom.id_apply,smul_add,smul_comm Complex.I r] }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ he
    have hz := d.real_split h x.property y.property (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext hz.1) (Subtype.ext hz.2)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨u,v,hx⟩ := d.mem_span x x.property
    exact ⟨(⟨_,u,rfl⟩,⟨_,v,rfl⟩),Subtype.ext hx.symm⟩
  have e := (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq
  rw [finrank_prod,← Module.finrank_mul_finrank ℝ ℂ d.L,Complex.finrank_real_complex] at e
  have k := d.v.finrank_range_add_finrank_ker
  rw [show finrank ℝ (E 3) = 3 by simp [E]] at k
  have l := d.L.finrank_add_finrank_orthogonal
  rw [d.dim] at l
  unfold W K
  unfold R at e
  omega

theorem fixedL (k : d.H) (x : V) (hx : x ∈ d.L) : jet d.A d.p k.val x = x := by
  obtain ⟨u,v,rfl⟩ := d.mem_span x hx
  rw [map_add,d.complex k,jet_fix _ _ u _ (d.velocity u) k,jet_fix _ _ v _ (d.velocity v) k]


theorem transverse :
    ∃ D : d.H → d.W ≃ₗᵢ[ℂ] d.W,
      (∀ h x, (D h x : V) = jet d.A d.p h.val x) ∧
      (∀ h k x, D (h*k) x = D h (D k x)) ∧
      (∀ x, Continuous (fun h => D h x)) ∧
      (∀ h, (∀ x, D h x = x) → h = 1) := by
  let A := d.A
  let p := d.p
  let L := d.L
  let W := d.W
  let U := fun h : d.H => unitary (jet A p h.val) (d.metric h) (d.complex h)
  have fix (h : d.H) (x : V) (hx : x ∈ L) : U h x = x := d.fixedL h x hx
  have inv (h : d.H) (x : W) : U h x ∈ W := by
    apply (mem_orthogonal L _).mpr
    intro y hy
    rw [← fix h y hy, LinearIsometryEquiv.inner_map_map]
    exact (mem_orthogonal L _).mp x.property y hy
  let R : d.H → W →ₗᵢ[ℂ] W := fun h =>
    { toFun := fun x => ⟨U h x,inv h x⟩
      map_add' := fun x y => Subtype.ext (map_add (U h) (x : V) (y : V))
      map_smul' := fun z x => Subtype.ext (map_smul (U h) z (x : V))
      norm_map' := fun x => (U h).norm_map x }
  let D : d.H → W ≃ₗᵢ[ℂ] W := fun h =>
    LinearIsometryEquiv.ofSurjective (R h) (LinearMap.injective_iff_surjective.mp (R h).injective)
  refine ⟨D,fun _ _ => rfl,fun h k x => Subtype.ext (jet_mul A p h k x),?_,?_⟩
  · intro x
    have ct : Continuous (fun h : d.H => jet A p h.val) := by
      apply continuous_iff_continuousAt.mpr
      intro h
      exact (A.joint p h.val h.property).comp (f := fun z : d.H => (A.c p p,z.val))
        (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
    exact (ct.clm_apply (continuous_const (y := (x : V)))).subtype_mk (fun h => inv h x)
  · intro h hh
    apply jet_faithful A p _ h
    · ext x
      obtain ⟨y,hy,z,hz,rfl⟩ := L.exists_add_mem_mem_orthogonal x
      change U h (y+z) = y+z
      rw [map_add,fix h y hy]
      exact congrArg (y + ·) (congrArg Subtype.val (hh ⟨z,hz⟩))
    · intro k hk
      ext x
      change jet A p (k*k).val x = x
      rw [jet_mul A p k k, hk]
      rfl


theorem free (h : d.isotropic) (hr : finrank ℝ d.K = 0) : d.H = ⊥ := by
  obtain ⟨D,_,_,_,hf⟩ := d.transverse
  have hz := (d.transverse_dim h).trans hr
  have : Subsingleton d.W := finrank_zero_iff.mp hz
  apply bot_unique
  intro g hg
  exact congrArg Subtype.val (hf ⟨g,hg⟩ (fun x => Subsingleton.elim _ _))

end Base
end Geo
