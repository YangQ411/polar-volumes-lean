import Results.OpenBlock
import Results.OpenLinear
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted Filter
open scoped Topology
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000

variable {K Q X : Type} [TopologicalSpace K] [DiscreteTopology K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {w : K → K → ℝ} {p : K → Q}

def atSite (G : Block (X0 w p)) (x : K) : Block ℝ :=
  ⟨val G.a x,val G.d x,val G.c x,val G.e x⟩

def atInc (H : Block (X →L[ℝ] X0 w p)) (k : X) (x : K) : Block ℝ :=
  ⟨val (H.a k) x,val (H.d k) x,val (H.c k) x,val (H.e k) x⟩

def detField (G : Block (X0 w p)) : X0 w p :=
  product w p G.a G.d - product w p G.c G.c - product w p G.e G.e

theorem detField_val (G : Block (X0 w p)) (x : K) :
    val (detField G) x = determinant (atSite G x) := by
  simp only [determinant,atSite,sq]
  rfl

def linearTerm (G : Block (X0 w p)) (H : Block (X →L[ℝ] X0 w p)) :
    X →L[ℝ] X0 w p :=
  (product w p G.a).comp H.d + (product w p G.d).comp H.a -
    (2:ℝ) • (product w p G.c).comp H.c - (2:ℝ) • (product w p G.e).comp H.e

def squaring {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : Bilin Y) (H : Block (X →L[ℝ] Y)) : QuadraticMap X Y :=
  m.bilinearComp H.a H.d - m.bilinearComp H.c H.c - m.bilinearComp H.e H.e

def squareTerm (H : Block (X →L[ℝ] X0 w p)) : QuadraticMap X (X0 w p) :=
  squaring (X:=X) (Y:=X0 w p) (product w p) H

theorem linear_val (G : Block (X0 w p)) (H : Block (X →L[ℝ] X0 w p)) (k : X) (x : K) :
    val (linearTerm G H k) x = mixed (atSite G x) (atInc H k x) := by
  change val G.a x * val (H.d k) x + val G.d x * val (H.a k) x -
    2*(val G.c x * val (H.c k) x) - 2*(val G.e x * val (H.e k) x) = _
  simp only [mixed,atSite,atInc,mul_assoc]

theorem square_val (H : Block (X →L[ℝ] X0 w p)) (k : X) (x : K) :
    val (squareTerm H k k) x = determinant (atInc H k x) := by
  simp only [determinant,atInc,sq]
  rfl

def post {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : Y →L[ℝ] Y) (b : X →L[ℝ] X →L[ℝ] Y) : X →L[ℝ] X →L[ℝ] Y :=
  (ContinuousLinearMap.compL ℝ X Y Y a).comp b

theorem normalized_terms (G : Block (X0 w p)) (H : Block (X →L[ℝ] X0 w p))
    {δ : ℝ} (hd : 0 < δ) (hg : ∀ x, δ ≤ determinant (atSite G x)) :
    ∃ (T : X →L[ℝ] X0 w p) (B : QuadraticMap X (X0 w p)),
      ∀ k x, val (T k) x = mixed (atSite G x) (atInc H k x) / determinant (atSite G x) ∧
        val (B k k) x = determinant (atInc H k x) / determinant (atSite G x) ∧
        1 + val (T k + B k k) x =
          determinant (plus (atSite G x) (atInc H k x)) / determinant (atSite G x) := by
  obtain ⟨v,hv,_⟩ := reciprocal hd (detField G) (by intro x; rw [detField_val];exact hg x)
  refine ⟨(product w p v).comp (linearTerm G H),post (X:=X) (Y:=X0 w p) (product w p v) (squareTerm H),?_⟩
  intro k x
  change val v x * val (linearTerm G H k) x = _ ∧
    val v x * val (squareTerm H k k) x = _ ∧
    1 + (val v x * val (linearTerm G H k) x + val v x * val (squareTerm H k k) x) = _
  rw [hv,detField_val,linear_val,square_val,det_add]
  have h := (hd.trans_le (hg x)).ne'
  constructor
  · rw [div_eq_mul_inv,mul_comm]
  constructor
  · rw [div_eq_mul_inv,mul_comm]
  field_simp
  ring

#print axioms normalized_terms
end PolarVolumes.OpenPath
