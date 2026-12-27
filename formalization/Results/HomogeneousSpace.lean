import Results.SobolevFirst
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000
variable {V : Set Z}

abbrev Ambient (V : Set Z) := PiLp 2 (fun _ : Option Idx => Scalar V)

def component (i : Option Idx) : Ambient V →L[ℝ] Scalar V :=
  PiLp.proj 2 _ i

def Core (V : Set Z) : Submodule ℝ (Ambient V) where
  carrier := {x | ∃ u, Test V u ∧ (⇑(x none) =ᵐ[volume.restrict V] u) ∧
    ∀ i, ⇑(x (some i)) =ᵐ[volume.restrict V] fun z => realGrad u z i}
  zero_mem' := by
    refine ⟨0,⟨contDiff_const,?_,?_⟩,Lp.coeFn_zero _ _ _,?_⟩
    · simp [HasCompactSupport]
    · simp
    intro i
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict V)).trans
      (Eventually.of_forall fun z => by simp [realGrad])
  add_mem' := by
    rintro x y ⟨u,hu,eu,du⟩ ⟨v,hv,ev,dv⟩
    refine ⟨u+v,⟨hu.smooth.add hv.smooth,hu.compact.add hv.compact,
      (tsupport_add u v).trans (union_subset hu.inside hv.inside)⟩,?_,?_⟩
    · exact (Lp.coeFn_add (x none) (y none)).trans (eu.add ev)
    intro i
    refine (Lp.coeFn_add _ _).trans ((EventuallyEq.add (du i) (dv i)).trans ?_)
    filter_upwards with z
    simp only [Pi.add_apply,realGrad,fderiv_add (hu.smooth.differentiable (by simp) z)
      (hv.smooth.differentiable (by simp) z),add_apply]
  smul_mem' := by
    rintro c x ⟨u,hu,eu,du⟩
    refine ⟨fun z => c * u z,⟨contDiff_const.mul hu.smooth,hu.compact.mul_left,
      tsupport_mul_subset_right.trans hu.inside⟩,?_,?_⟩
    · refine (Lp.coeFn_smul c (x none)).trans ?_
      filter_upwards [eu] with z hz
      simp [hz]
    intro i
    refine (Lp.coeFn_smul c (x (some i))).trans ?_
    filter_upwards [du i] with z hz
    simp only [Pi.smul_apply,hz,realGrad,smul_eq_mul]
    rw [fderiv_fun_mul (differentiableAt_const c)
      (hu.smooth.differentiable (by simp) z)]
    simp

def zeroSpace (V : Set Z) := (Core V).topologicalClosure

instance completeSpaceZeroSpace : CompleteSpace (zeroSpace V) :=
  (Core V).isClosed_topologicalClosure.completeSpace_coe

theorem zeroSpace_weak (ho : IsOpen V) (u : zeroSpace V) :
    WeakFirst (u.val none) (fun i => u.val (some i)) := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (show u.val ∈ closure (Core V : Set (Ambient V)) from u.property)
  choose v hv he hd using (show ∀ n, ∃ v, Test V v ∧ (⇑(x n none) =ᵐ[volume.restrict V] v) ∧
    ∀ i, ⇑(x n (some i)) =ᵐ[volume.restrict V] fun z => realGrad v z i from hx)
  have H (i : Option Idx) : Tendsto (fun n => x n i) atTop (𝓝 (u.val i)) :=
    (component (V:=V) i).continuous.continuousAt.tendsto.comp ht
  exact weak_first ho (fun n => (hv n).smooth) (H none) he
    (fun i => H (some i)) (fun i n => hd n i)

#print axioms zeroSpace_weak

end PolarVolumes.LocalLift.Sobolev.Dirichlet
