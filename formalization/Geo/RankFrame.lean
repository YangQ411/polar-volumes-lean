import Geo.RankSide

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

set_option synthInstance.maxSize 3000
set_option maxHeartbeats 2000000

abbrev R := LinearMap.range d.v

theorem extended (h : d.isotropic) :
    ∃ F : (d.R × d.R × d.W) ≃L[ℝ] V,
      ∀ x y z, F (x,y,z) = (x : V) + (-Complex.I) • (y : V) + (z : V) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have : FiniteDimensional ℝ d.W := FiniteDimensional.trans ℝ ℂ d.W
  let L : d.R × d.R × d.W →ₗ[ℝ] V :=
    { toFun := fun p => (p.1 : V) + (-Complex.I) • (p.2.1 : V) + (p.2.2 : V)
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,smul_add]
        abel
      map_smul' := by
        intro a p
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
          RingHom.id_apply,smul_add,smul_comm (-Complex.I) a] }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,y,z⟩ he
    change (x : V) + (-Complex.I) • (y : V) + (z : V) = 0 at he
    have hx : (x : V) ∈ d.L := Submodule.subset_span x.property
    have hy : (y : V) ∈ d.L := Submodule.subset_span y.property
    have eq := Submodule.disjoint_def'.mp d.L.orthogonal_disjoint _
      (d.L.add_mem hx (d.L.smul_mem (-Complex.I) hy)) _ (d.W.neg_mem z.property)
        (eq_neg_of_add_eq_zero_left he)
    rw [eq,zero_add] at he
    rw [neg_smul,← smul_neg] at eq
    obtain ⟨h₁,h₂⟩ := d.real_split h x.property (d.R.neg_mem y.property) eq
    exact Prod.ext (Subtype.ext h₁)
      (Prod.ext (Subtype.ext (neg_eq_zero.mp h₂)) (Subtype.ext he))
  have hs : Function.Surjective L := by
    intro x
    obtain ⟨y,hy,z,hz,rfl⟩ := d.L.exists_add_mem_mem_orthogonal x
    obtain ⟨u,v,rfl⟩ := d.mem_span y hy
    refine ⟨(⟨_,u,rfl⟩,⟨_, -v,rfl⟩,⟨z,hz⟩),?_⟩
    change d.v u + (-Complex.I) • d.v (-v) + z = _
    rw [map_neg,smul_neg,neg_smul,neg_neg]
  exact ⟨(LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv,fun _ _ _ => rfl⟩

theorem freeDirections (hr : finrank ℝ d.K = 0) :
    ∃ P : E 3 ≃L[ℝ] d.R, ∀ u, (P u : V) = d.v u := by
  have : Subsingleton d.K := finrank_zero_iff.mp hr
  have hi : Function.Injective d.v := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : d.K) 0)
  exact ⟨(LinearEquiv.ofInjective d.v hi).toContinuousLinearEquiv,fun _ => rfl⟩

theorem freeFrame (h : d.isotropic) (hr : finrank ℝ d.K = 0) :
    ∃ F : (E 3 × E 3) ≃L[ℝ] V, ∀ x y, F (x,y) = d.v x + (-Complex.I) • d.v y := by
  obtain ⟨P,hP⟩ := d.freeDirections hr
  obtain ⟨F,hF⟩ := d.extended h
  have : Subsingleton d.W := finrank_zero_iff.mp ((d.transverse_dim h).trans hr)
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have : FiniteDimensional ℝ d.W := FiniteDimensional.trans ℝ ℂ d.W
  let L : d.R →ₗ[ℝ] d.R × d.W := LinearMap.inl ℝ _ _
  have hi : Function.Injective L := fun x y hxy => congrArg Prod.fst hxy
  have hs : Function.Surjective L := fun z => ⟨z.1,Prod.ext rfl (Subsingleton.elim _ _)⟩
  let Q := P.trans (LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv
  refine ⟨(P.prodCongr Q).trans F,?_⟩
  intro x y
  change F (P x,P y,0) = _
  rw [hF,hP,hP,Submodule.coe_zero,add_zero]

theorem sideDirections (hr : finrank ℝ d.K = 1) (B : SideSplit d.H d.K) :
    ∃ P : E 2 ≃L[ℝ] d.R, ∀ u, (P u : V) = d.v (B.A (0,u)) := by
  let P := d.v.rangeRestrict.comp (B.A.toLinearMap.comp (LinearMap.inr ℝ ℝ (E 2)))
  have hz (t : ℝ) : d.v (B.A (t,0)) = 0 := by
    rw [B.real_eq]
    simp only [Pi.zero_apply,zero_smul,add_zero,map_smul,
      show d.v (ivec (B.U (1,0))) = 0 from B.member,smul_zero]
  have hs : Function.Surjective P := by
    intro x
    obtain ⟨v,hv⟩ := x.property
    obtain ⟨⟨t,u⟩,rfl⟩ := B.A.surjective v
    refine ⟨u,Subtype.ext ?_⟩
    change d.v (B.A (0,u)) = _
    rw [← hv,show (t,u) = (t,(0:E 2)) + (0,u) by simp,map_add,map_add,hz,zero_add]
  have ht := d.v.finrank_range_add_finrank_ker
  rw [show finrank ℝ (E 3) = 3 by simp [E],show finrank ℝ (LinearMap.ker d.v) = 1 from hr] at ht
  have hd : finrank ℝ (E 2) = finrank ℝ d.R := by
    rw [show finrank ℝ (E 2) = 2 by simp [E]]
    unfold R
    omega
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=P) hd).mpr hs
  exact ⟨(LinearEquiv.ofBijective P ⟨hi,hs⟩).toContinuousLinearEquiv,fun _ => rfl⟩

theorem sideFrame (h : d.isotropic) (hr : finrank ℝ d.K = 1) (B : SideSplit d.H d.K)
    (rot : ∀ (k : d.H) (x : V), x ∈ d.W → jet d.A d.p k.val x = (B.e k : ℂ) • x) :
    ∃ (F : (E 2 × E 2 × ℂ) ≃L[ℝ] V) (W : ℂ ≃L[ℂ] d.W),
      (∀ x y z, F (x,y,z) = d.v (B.A (0,x)) + (-Complex.I) • d.v (B.A (0,y)) + (W z : V)) ∧
      ∀ (k : d.H) x y z, jet d.A d.p k.val (F (x,y,z)) = F (x,y,(B.e k : ℂ)*z) := by
  obtain ⟨P,hP⟩ := d.sideDirections hr B
  obtain ⟨F,hF⟩ := d.extended h
  have hd := (d.transverse_dim h).trans hr
  let W : ℂ ≃L[ℂ] d.W :=
    (LinearEquiv.ofFinrankEq _ _ (show finrank ℂ ℂ = finrank ℂ d.W by rw [hd]; simp)).toContinuousLinearEquiv
  have : FiniteDimensional ℝ d.W := FiniteDimensional.trans ℝ ℂ d.W
  let W' := (W.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  let A := (P.prodCongr (P.prodCongr W')).trans F
  have eq (x y z) : A (x,y,z) =
      d.v (B.A (0,x)) + (-Complex.I) • d.v (B.A (0,y)) + (W z : V) := by
    change F (P x,P y,W z) = _
    rw [hF,hP,hP]
  refine ⟨A,W,eq,?_⟩
  intro k x y z
  rw [eq,eq,map_add,map_add,d.complex k,jet_fix _ _ _ _ (d.velocity _) k,
    jet_fix _ _ _ _ (d.velocity _) k,rot _ _ (W z).property,← smul_eq_mul,map_smul]
  rfl

end Base
end Geo
