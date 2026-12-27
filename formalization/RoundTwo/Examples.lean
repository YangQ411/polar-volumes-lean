import RoundTwo.Lines
import RoundTwo.Minimum
import RoundTwo.ClearingIncidence

open Matrix Set PolarVolumes.Area PolarVolumes.Incidence RoundTwo.Polygon
noncomputable section
namespace RoundTwo.Examples

variable {n : ℕ}
abbrev Pt := ℤ × ℤ
def realPt (v : Pt) : Plane := ![(v.1 : ℝ),(v.2 : ℝ)]
def side (a b c : Pt) :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def Test (p : Fin n → Pt) (c : Pt) : Prop :=
  (∀ i j, i ≠ j → p i ≠ p j) ∧
  (∀ i j, j ≠ i → j ≠ finRotate n i → 0 < side (p i) (p (finRotate n i)) (p j)) ∧
  ∀ i, 0 < side (n • p i) (n • p (finRotate n i)) c
instance (p : Fin n → Pt) (c : Pt) : Decidable (Test p c) := by unfold Test; infer_instance

def Realized (p : Fin n → Pt) : Prop :=
  ∃ G : Fan (Fin n), G.p = realPt ∘ p ∧ G.next = finRotate n ∧
    G.body.extremePoints ℝ = range (realPt ∘ p) ∧
    (∀ i, RationalPoint (G.p i)) ∧
    ∃ o ∈ interior G.body, RationalPoint o ∧
      ∃! z, z ∈ interior G.body ∧ IsMinOn G.polarArea (interior G.body) z ∧
        0 < G.polarArea z ∧
        G.polarArea z = Clearing.signed (finRotate n) (facets G o) (xy (z-o)) ∧
        ∀ i, Clearing.localized (finRotate n) (facets G o) i (xy (z-o))

theorem certify (hn : 3 ≤ n) (p : Fin n → Pt) (c : Pt) (h : Test p c) : Realized p := by
  let : NeZero n := ⟨by omega⟩
  let v := realPt ∘ p
  let σ := finRotate n
  have hi : Function.Injective v := by
    intro i j eq
    by_contra ne
    apply h.1 i j ne
    have e := congrFun eq 0
    have f := congrFun eq 1
    simp [v,realPt] at e f
    exact Prod.ext e f
  have hm : ∀ i, σ i ≠ i := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    have h' : n = k + 3 := by omega
    unfold σ
    clear hk
    subst n
    exact Cyclic.rotate_ne k
  have he : ∀ i, Edge v i (σ i) := by
    intro i
    refine ⟨hm i,fun j hj hk => ?_⟩
    have t := h.2.1 i j hj hk
    simp [side] at t
    simp [turn,wedge,v,realPt,σ]
    exact_mod_cast t
  let G := fan hi σ he (by simpa)
  let x : Plane := (n : ℝ)⁻¹ • realPt c
  have hx : x ∈ interior G.body := by
    rw [G.interior_iff]
    intro i
    change 0 < dot (v i) (outward (v i) (v (σ i))) - dot x (outward (v i) (v (σ i)))
    rw [delta]
    have hn' : 0 < (n : ℝ) := by positivity
    have hw : (0 : ℝ) < (side (n • p i) (n • p (σ i)) c : ℝ) := by exact_mod_cast h.2.2 i
    apply pos_of_mul_pos_right _ (sq_nonneg (n : ℝ))
    convert hw using 1
    simp [side,wedge,x,v,realPt,nsmul_eq_mul]
    field_simp
  refine ⟨G,rfl,rfl,G.extreme,?_,x,hx,?_,?_⟩
  · intro i j
    fin_cases j
    · exact ⟨((p i).1 : ℚ),by simp [G,fan,v,realPt]⟩
    · exact ⟨((p i).2 : ℚ),by simp [G,fan,v,realPt]⟩
  · intro j
    fin_cases j
    · exact ⟨(n : ℚ)⁻¹ * c.1,by simp [x,realPt]⟩
    · exact ⟨(n : ℚ)⁻¹ * c.2,by simp [x,realPt]⟩
  obtain ⟨z,⟨hz,hmz⟩,hu⟩ := G.uniqueMinimum ⟨x,hx⟩
  obtain ⟨_,ha,hc⟩ := (incidenceModel G x hx).2.1 z hz
  have ec : cyclic G = σ := Equiv.ext (fun _ => rfl)
  rw [ec] at ha hc
  refine ⟨z,⟨hz,hmz,Minimum.positive G z hz,?_,fun i =>
    (Clearing.localized_iff σ _ i _ hm).mpr (hc.mp hmz)⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  rw [ha]
  simp [Clearing.signed,Cyclic.half,σ,div_eq_mul_inv,mul_comm]

def caseT : Fin 3 → Pt := ![(0,0),(1,0),(0,1)]
def caseQ : Fin 4 → Pt := ![(-1,0),(-1,-1),(1,0),(0,1)]
def caseH : Fin 6 → Pt := ![(1,3),(0,2),(0,1),(1,0),(2,0),(2,1)]
def caseO : Fin 5 → Pt := ![(-1,-2),(0,-1),(1,3),(0,2),(-1,-1)]
def caseP : Fin 5 → Pt := ![(0,0),(1,0),(3,1),(2,4),(0,1)]
def caseA : Fin 4 → Pt := ![(0,0),(1,0),(3,1),(0,2)]
def caseW : Fin 4 → Pt := ![(0,0),(1,0),(3,1),(1,2)]
def caseB : Fin 4 → Pt := ![(0,0),(1,0),(3,1),(0,1)]
def caseC : Fin 4 → Pt := ![(0,0),(1,0),(1,1),(0,1)]
def caseE : Fin 5 → Pt := ![(0,0),(2,0),(3,1),(2,4),(0,3)]
def caseF : Fin 6 → Pt := ![(0,0),(1,0),(3,1),(4,3),(1,5),(0,2)]
def caseG : Fin 7 → Pt := ![(0,0),(1,0),(3,1),(4,3),(3,7),(1,5),(0,2)]
def caseS : Fin 6 → Pt := ![(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
def casePar : Fin 4 → Pt := ![(0,0),(2,0),(3,1),(1,1)]

set_option maxHeartbeats 2000000 in
theorem exceptional :
    Realized caseT ∧ Realized caseQ ∧ Realized caseH ∧ Realized caseO ∧ Realized caseP ∧ Realized caseA ∧ Realized caseW ∧ Realized caseB ∧ Realized caseC ∧ Realized caseE ∧ Realized caseF ∧ Realized caseG ∧ Realized caseS ∧ Realized casePar := by
  exact ⟨certify (by decide) caseT (1,1) (by decide),
    certify (by decide) caseQ (-1,0) (by decide),
    certify (by decide) caseH (6,7) (by decide),
    certify (by decide) caseO (-1,1) (by decide),
    certify (by decide) caseP (6,6) (by decide),
    certify (by decide) caseA (4,3) (by decide),
    certify (by decide) caseW (5,3) (by decide),
    certify (by decide) caseB (4,2) (by decide),
    certify (by decide) caseC (2,2) (by decide),
    certify (by decide) caseE (7,8) (by decide),
    certify (by decide) caseF (9,11) (by decide),
    certify (by decide) caseG (12,18) (by decide),
    certify (by decide) caseS (0,0) (by decide),
    certify (by decide) casePar (6,2) (by decide)⟩

end RoundTwo.Examples
