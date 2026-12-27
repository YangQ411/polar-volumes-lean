import Fwd.CloseStart
import Fwd.SmallStep
import Results.Spherical
import Mathlib.Geometry.Manifold.Instances.Sphere

open CategoryTheory P2Q P2Union P2Link MeasureTheory Set Metric
open scoped Real ContDiff Manifold
noncomputable section
namespace Fwd.Round
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

abbrev Y := (ℂ × ℂ) × ℂ
abbrev E := EuclideanSpace ℂ (Fin 3)
abbrev S := sphere (0 : E) 1
def U : Set Y := {z | z.1.1 ≠ 0}
def V : Set Y := {z | z.1.2 ≠ 0}
def W : Set Y := {z | z.2 ≠ 0}

theorem op : IsOpen U ∧ IsOpen V ∧ IsOpen W := by
  refine ⟨isOpen_ne_fun (f := fun z : Y => z.1.1) (by fun_prop) continuous_const,
    isOpen_ne_fun (f := fun z : Y => z.1.2) (by fun_prop) continuous_const,
    isOpen_ne_fun (f := fun z : Y => z.2) (by fun_prop) continuous_const⟩
def first : U ≃ₜ ℂ × ℂ × Cstar where
  toFun x := (x.val.1.2,x.val.2,⟨x.val.1.1,x.property⟩)
  invFun y := ⟨((y.2.2.val,y.1),y.2.1),y.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def second : V ≃ₜ ℂ × ℂ × Cstar where
  toFun x := (x.val.1.1,x.val.2,⟨x.val.1.2,x.property⟩)
  invFun y := ⟨((y.1,y.2.2.val),y.2.1),y.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def third : W ≃ₜ ℂ × ℂ × Cstar where
  toFun x := (x.val.1.1,x.val.1.2,⟨x.val.2,x.property⟩)
  invFun y := ⟨((y.1,y.2.1),y.2.2.val),y.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def both : ↥(U ∩ V) ≃ₜ ℂ × Cstar × Cstar where
  toFun x := (x.val.2,⟨x.val.1.1,x.property.1⟩,⟨x.val.1.2,x.property.2⟩)
  invFun y := ⟨((y.2.1.val,y.2.2.val),y.1),y.2.1.property,y.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def finalOverlap : ↥(W ∩ (U ∪ V)) ≃ₜ Close.Shape where
  toFun x := (⟨x.val.1,by
    intro h
    rcases x.property.2 with a|b
    · exact a (congrArg Prod.fst h)
    · exact b (congrArg Prod.snd h)⟩,⟨x.val.2,x.property.1⟩)
  invFun y := ⟨(y.1.val,y.2.val),y.2.property,by
    change y.1.val.1 ≠ 0 ∨ y.1.val.2 ≠ 0
    by_contra! h
    exact y.1.property (Prod.ext h.1 h.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

abbrev All := U ∪ V ∪ W

theorem punctured : SimplyConnectedSpace ↥All ∧ betti ↥All 0 := by
  have s := Start.first U V op.1 op.2.1 first second both (fun _ => rfl) (fun _ => rfl)
  have h := Step.first U V op.1 op.2.1 first second both (fun _ => rfl) (fun _ => rfl)
  let _ := starPath
  let _ := P2Add.punctured
  let r : C(W,↥(W ∩ (U ∪ V))) :=
    ⟨fun x => finalOverlap.symm (⟨(1,0),by simp⟩,(third x).2.2),by fun_prop⟩
  refine ⟨?_,Step.close W (U ∪ V) op.2.2 (op.1.union op.2.1) third finalOverlap
    (fun _ => rfl) h.1⟩
  apply P2Add.attach s (op.1.union op.2.1) op.2.2 finalOverlap.symm.pathConnectedSpace third r
  intro x
  rfl

theorem isAll (x : Y) : x ∈ All ↔ x ≠ 0 := by
  change ((x.1.1 ≠ 0 ∨ x.1.2 ≠ 0) ∨ x.2 ≠ 0) ↔ x ≠ 0
  constructor
  · rintro h rfl
    simp at h
  · intro h
    by_contra! e
    exact h (Prod.ext (Prod.ext e.1.1 e.1.2) e.2)

theorem rank : Module.finrank ℝ E = 6 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ E]
  simp [Complex.finrank_real_complex,E]

def linear : Y ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
  rw [rank]
  simp [Y,Module.finrank_prod,Complex.finrank_real_complex])

def rad : All ≃ₜ ↥S × Ioi (0:ℝ) :=
  (linear.toHomeomorph.subtype (p := fun x => x ∈ All)
    (q := fun x => x ∈ ({0}ᶜ : Set E)) (fun x => by
      change x ∈ All ↔ linear x ≠ 0
      rw [isAll,map_ne_zero_iff _ linear.injective])).trans (homeomorphUnitSphereProd E)

abbrev P := ↥S × Ioi (0:ℝ)
def πS : C(P,S) := ContinuousMap.fst
def sec : C(S,P) := ⟨fun x => (x,⟨1,mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1)⟩),continuous_id.prodMk continuous_const⟩

def h : (sec.comp πS).Homotopy (ContinuousMap.id P) where
  toFun u := (u.2.1,⟨(1-u.1.val) + u.1.val * u.2.2.val,by
    have ht := u.1.property
    have hx : 0 < u.2.2.val := u.2.2.property
    rw [mem_Ioi]
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hx)⟩)
  continuous_toFun := by fun_prop
  map_zero_left := by intro x; simp [sec,πS]
  map_one_left := by intro x; simp

def equiv : ContinuousMap.HomotopyEquiv P S where
  toFun := πS
  invFun := sec
  left_inv := ⟨h⟩
  right_inv := by rw [show πS.comp sec = ContinuousMap.id S from rfl]

theorem topology : SimplyConnectedSpace S ∧ betti S 0 := by
  have hs := punctured.1
  have hp := punctured.2
  have _ := hp.1
  let e := (Close.homeo 2 rad).trans (SmallCircle.hIso 2 πS sec h (by rw [show πS.comp sec = ContinuousMap.id S from rfl]; exact .refl _))
  exact ⟨(equiv.symm.trans rad.symm.toHomotopyEquiv).simplyConnectedSpace,
    Module.Finite.of_surjective e.toLinearMap e.surjective, e.finrank_eq.symm.trans hp.2⟩

local instance five : Fact (Module.finrank ℝ E = 5 + 1) := ⟨rank⟩
theorem smooth :
    Nonempty S ∧ CompactSpace S ∧ ConnectedSpace S ∧ T2Space S ∧ SecondCountableTopology S ∧
    IsManifold (𝓡 5) ∞ S ∧ ContMDiff (𝓡 5) 𝓘(ℝ,E) ∞ (Subtype.val : S → E) := by
  let _ := topology.1
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,contMDiff_coe_sphere⟩

theorem surface : (volume : Measure E).toSphere.real univ = π^3 := by
  rw [Measure.toSphere_real_apply_univ,measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k := 3) rank]
  simp [rank,Nat.factorial,ENNReal.toReal_ofReal (show 0 ≤ π^3/6 by positivity)]
  ring


#check Y
#print axioms Y
#check E
#print axioms E
#check S
#print axioms S
#check U
#print axioms U
#check V
#print axioms V
#check W
#print axioms W
#check op
#print axioms op
#check first
#print axioms first
#check second
#print axioms second
#check third
#print axioms third
#check both
#print axioms both
#check finalOverlap
#print axioms finalOverlap
#check All
#print axioms All
#check punctured
#print axioms punctured
#check isAll
#print axioms isAll
#check rank
#print axioms rank
#check linear
#print axioms linear
#check rad
#print axioms rad
#check P
#print axioms P
#check sec
#print axioms sec
#check h
#print axioms h
#check equiv
#print axioms equiv
#check topology
#print axioms topology
#check smooth
#print axioms smooth
#check surface
#print axioms surface
end Fwd.Round
