import Results.PlusAtlasSmooth
import Mathlib.Analysis.Complex.Convex

noncomputable section
namespace P2Q
open PolarVolumes PolarVolumes.Analytic PolarVolumes.Plus.Quadratic
open Set

abbrev X := Moment.target ray
abbrev A : Set X := (patch 3).source
abbrev B : Set X := (patch 0).source
abbrev I : Set X := A ∩ B
abbrev Cstar := {z : ℂ // z ≠ 0}

theorem opens : IsOpen A ∧ IsOpen B ∧ IsOpen I :=
  ⟨(patch 3).open_source,(patch 0).open_source,
    (patch 3).open_source.inter (patch 0).open_source⟩

def cyl : cylinder ≃ₜ ℂ × ℂ × Cstar where
  toFun z := (z.val 0,z.val 1,⟨z.val 2,z.property⟩)
  invFun p := ⟨![p.1,p.2.1,p.2.2.val],p.2.2.property⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by
    have h (i : Fin 3) : Continuous (fun z : cylinder => z.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (h 0).prodMk ((h 1).prodMk ((h 2).subtype_mk _))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

def aCoord : A ≃ₜ ℂ × ℂ × Cstar := (patch 3).chart.toHomeomorphSourceTarget.trans cyl
def bCoord : B ≃ₜ ℂ × ℂ × Cstar := (patch 0).chart.toHomeomorphSourceTarget.trans cyl

def incA : C(I,A) := ⟨fun x => ⟨x.val,x.property.1⟩,by fun_prop⟩
def incB : C(I,B) := ⟨fun x => ⟨x.val,x.property.2⟩,by fun_prop⟩

theorem lattice : (patch 3).f (patch 0).w = (1,0,-3) := by decide

theorem character (p : ℂ × ℂ × Cstar) :
    (aCoord.symm p).val.val (patch 0).w = p.1 * (p.2.2.val ^ 3)⁻¹ := by
  let z : W := ![p.1,p.2.1,p.2.2.val]
  change ((patch 3).write z).val (patch 0).w = _
  rw [(patch 3).write_val z p.2.2.property, Patch.monomial,lattice,coeff]
  simp [z,zpow_neg]

theorem meet (p : ℂ × ℂ × Cstar) :
    (aCoord.symm p).val ∈ B ↔ p.1 ≠ 0 := by
  change (aCoord.symm p).val.val (patch 0).w ≠ 0 ↔ _
  rw [character]
  simp [p.2.2.property]

def back (q : ℂ × Cstar × Cstar) : ℂ × ℂ × Cstar :=
  (q.2.2.val * q.2.1.val ^ 3,q.1,q.2.1)

def iCoord : I ≃ₜ ℂ × Cstar × Cstar where
  toFun x := ((aCoord (incA x)).2.1,(aCoord (incA x)).2.2,(bCoord (incB x)).2.2)
  invFun q := ⟨(aCoord.symm (back q)).val,(aCoord.symm (back q)).property,
    (meet _).mpr (mul_ne_zero q.2.2.property (pow_ne_zero 3 q.2.1.property))⟩
  left_inv x := by
    let p := aCoord (incA x)
    have h : (bCoord (incB x)).2.2.val = p.1 * (p.2.2.val ^ 3)⁻¹ := by
      rw [← character, show aCoord.symm p = incA x from aCoord.symm_apply_apply _]
      rfl
    have e : back (p.2.1,p.2.2,(bCoord (incB x)).2.2) = p := by
      refine Prod.ext ?_ rfl
      change (bCoord (incB x)).2.2.val * p.2.2.val ^ 3 = p.1
      rw [h, mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 p.2.2.property),mul_one]
    apply Subtype.ext
    change (aCoord.symm (back (p.2.1,p.2.2,(bCoord (incB x)).2.2))).val = x.val
    rw [e,show aCoord.symm p = incA x from aCoord.symm_apply_apply _]
    rfl
  right_inv q := by
    apply Prod.ext
    · change (aCoord (aCoord.symm (back q))).2.1 = q.1
      rw [Homeomorph.apply_symm_apply]
      rfl
    apply Prod.ext
    · change (aCoord (aCoord.symm (back q))).2.2 = q.2.1
      rw [Homeomorph.apply_symm_apply]
      rfl
    apply Subtype.ext
    change (aCoord.symm (back q)).val.val (patch 0).w = q.2.2.val
    rw [character]
    change q.2.2.val * q.2.1.val ^ 3 * (q.2.1.val ^ 3)⁻¹ = q.2.2.val
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 q.2.1.property),mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold back; fun_prop

theorem incA_proj (x : I) : (aCoord (incA x)).2.2 = (iCoord x).2.1 := rfl
theorem incB_proj (x : I) : (bCoord (incB x)).2.2 = (iCoord x).2.2 := rfl

theorem starPath : PathConnectedSpace Cstar := by
  exact (unitsHomeomorphNeZero (G₀ := ℂ)).pathConnectedSpace

theorem paths : PathConnectedSpace A ∧ PathConnectedSpace B ∧ PathConnectedSpace I := by
  let _ := starPath
  exact ⟨aCoord.symm.pathConnectedSpace,bCoord.symm.pathConnectedSpace,iCoord.symm.pathConnectedSpace⟩

#check X
#print axioms X
#check A
#print axioms A
#check B
#print axioms B
#check I
#print axioms I
#check Cstar
#print axioms Cstar
#check opens
#print axioms opens
#check cyl
#print axioms cyl
#check aCoord
#print axioms aCoord
#check bCoord
#print axioms bCoord
#check incA
#print axioms incA
#check incB
#print axioms incB
#check lattice
#print axioms lattice
#check character
#print axioms character
#check meet
#print axioms meet
#check back
#print axioms back
#check iCoord
#print axioms iCoord
#check incA_proj
#print axioms incA_proj
#check incB_proj
#print axioms incB_proj
#check starPath
#print axioms starPath
#check paths
#print axioms paths
end P2Q
