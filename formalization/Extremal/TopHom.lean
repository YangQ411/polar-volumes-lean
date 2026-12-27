import Fwd.SmallStep
import Orbit
import BPeriod
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
noncomputable section
namespace Extremal
open Set CategoryTheory P2T P2Q Fwd
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2600

open P2B

abbrev Rad := Circle × Ioi (0:ℝ)

def rad : Cstar ≃ₜ Rad := homeomorphUnitSphereProd ℂ
def circ : C(Rad,Circle) := ContinuousMap.fst
def unitRad : C(Circle,Rad) :=
  ⟨fun x => (x,⟨1,mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1)⟩),continuous_id.prodMk continuous_const⟩

def shrinkRad : (unitRad.comp circ).Homotopy (ContinuousMap.id Rad) where
  toFun u := (u.2.1,⟨(1-u.1.val) + u.1.val * u.2.2.val,by
    have ht := u.1.property
    have hx : 0 < u.2.2.val := u.2.2.property
    rw [mem_Ioi]
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hx)⟩)
  continuous_toFun := by fun_prop
  map_zero_left := by intro x; simp [unitRad,circ]
  map_one_left := by intro x; simp

theorem hCircle : FiniteDimensional ℚ (H 1 Circle) ∧ Module.finrank ℚ (H 1 Circle) = 1 := by
  let _ := SmallCircle.circle.2.1
  let e := (Close.homeo 1 rad).trans (SmallCircle.hIso 1 circ unitRad shrinkRad
    (by rw [show circ.comp unitRad = ContinuousMap.id Circle from rfl]; exact .refl _))
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    e.finrank_eq.symm.trans SmallCircle.circle.2.2⟩

def triple : T ≃ₜ Circle × Circle × Circle where
  toFun x := (x 0,x 1,x 2)
  invFun z := ![z.1,z.2.1,z.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd

theorem hTorus : FiniteDimensional ℚ (H 1 T) ∧ Module.finrank ℚ (H 1 T) = 3 := by
  let e := Close.prodIso (1 : Circle) (1 : Circle)
  let f := (Close.homeo 1 triple).trans (Close.prodIso (1 : Circle) ((1 : Circle),(1 : Circle)))
  let _ := hCircle.1
  let _ : FiniteDimensional ℚ (H 1 (Circle × Circle)) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  refine ⟨Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective,?_⟩
  rw [f.finrank_eq,Module.finrank_prod,e.finrank_eq,Module.finrank_prod,hCircle.2]

abbrev E2 := ℂ × ℂ
theorem punctured_equiv {δ : ℝ} (hd : 0 < δ) :
    Nonempty ({z : E2 // z ≠ 0} ≃ₜ ↥(P6.Chart.punctured (δ^2 / 2))) := by
  let r := Real.sqrt (2 * (δ^2 / 2))
  have hr : 0 < r := by unfold r; positivity
  let e : OpenPartialHomeomorph E2 E2 := OpenPartialHomeomorph.univBall (0 : E2) r
  have z : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have u : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have t : e.target = Metric.ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  let S := {z : E2 | z ≠ 0}
  have incl : S ⊆ e.source := u.symm ▸ subset_univ S
  have mem : (0:E2) ∈ e.source := u.symm ▸ mem_univ _
  have eq : e '' S = P6.Chart.punctured (δ^2/2) := by
    ext x
    change x ∈ e '' S ↔ x ∈ Metric.ball (0:E2) r ∧ x ≠ 0
    rw [← t]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.map_source (incl hy),fun h => hy (e.injOn (incl hy) mem (h.trans z.symm))⟩
    · rintro ⟨hx,hn⟩
      exact ⟨e.symm x, fun h => hn ((e.right_inv hx).symm.trans
        ((congrArg e h).trans z)),e.right_inv hx⟩
  exact ⟨e.homeomorphOfImageSubsetSource incl eq⟩

theorem hPunctured {δ : ℝ} (hd : 0 < δ) :
    Subsingleton (H 2 (Circle × ↥(P6.Chart.punctured (δ^2/2)))) := by
  let S := {z : E2 // z ≠ 0}
  let f : C(Circle × S,Close.Shape) :=
    ⟨fun u => (u.2,rad.symm (unitRad u.1)),by fun_prop⟩
  let g : C(Close.Shape,Circle × S) := ⟨fun x => ((rad x.2).1,x.1),by fun_prop⟩
  have h : g.comp f = ContinuousMap.id (Circle × S) := by
    apply ContinuousMap.ext
    intro u
    simp [g,f,unitRad]
  have inj : Function.Injective (push 2 f).hom := by
    intro x y he
    have ee : (push 2 f ≫ push 2 g).hom x = (push 2 f ≫ push 2 g).hom y :=
      congrArg (push 2 g).hom he
    rw [← compose,h,unitMap] at ee
    exact ee
  obtain ⟨e⟩ := punctured_equiv hd
  let b := Close.homeo 2 ((Homeomorph.refl Circle).prodCongr e.symm)
  exact ⟨fun _ _ => b.injective (inj (Close.vanishing.elim _ _))⟩

end Extremal
#print axioms Extremal.hTorus
#print axioms Extremal.hPunctured
