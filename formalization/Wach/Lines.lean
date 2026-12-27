import Wach.R14_CLASSIFICATION

noncomputable section
namespace Wach.Frame
open Table
variable {K : Type*} [Field K] (P : Frame K 4)
def H (i : Fin 4) := P.slack (P.v (i+1)) i
def J (i : Fin 4) := P.slack (P.v (i+2)) i
def Proper : Prop :=
  P.Incident ∧ P.sense ≠ 0 ∧ (∀ i, P.k i ≠ 0) ∧
  (∀ i, P.H i ≠ 0) ∧ ∀ i, P.J i ≠ 0

theorem proper_map {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (Q : Frame F 4) (h : Q.Genuine) (φ : F →+* K) : (Q.map φ).Proper := by
  have m (i j : Fin 4) :
      (Q.map φ).slack ((Q.map φ).v j) i = φ (Q.slack (Q.v j) i) := Q.map_slack φ _ _
  have hn : Q.sense ≠ 0 := by rcases h.orientation with e|e <;> simp [e]
  refine ⟨Q.map_incident φ h.incident,(map_ne_zero_iff φ φ.injective).mpr hn,?_,?_,?_⟩
  · intro i
    rw [map_k]
    exact (map_ne_zero_iff φ φ.injective).mpr (h.turn i).ne'
  · intro i
    unfold H
    rw [m]
    exact (map_ne_zero_iff φ φ.injective).mpr
      (h.strict _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)).ne'
  · intro i
    unfold J
    rw [m]
    exact (map_ne_zero_iff φ φ.injective).mpr
      (h.strict _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)).ne'

theorem finitePair (h : P.Proper) (i : Fin 4) :
    P.J i-P.H i ≠ 0 ↔ det (P.w i) (P.w (i+2)) ≠ 0 := by
  have e := P.slopeDiff h.1 i
  have h1 := h.2.2.1 (i+1)
  have h2 := h.2.2.2.1 (i+1)
  unfold H at h2
  rw [show i+1+1=i+2 by fin_cases i <;> decide] at h2
  unfold J H
  rw [← mul_ne_zero_iff_left h1,e]
  simp [h.2.1,h2]

def deleted (i : Fin 4) (p : Cells K) :=
  openPoint P.ratio p ∧ P.slack (P.bary p) i=0

theorem oppDeleted (h : P.Proper) {i : Fin 4} {p : Cells K} (hp : P.deleted i p) :
    P.deleted (i+2) p := by
  have hr := P.residual h.1 h.2.2.1 hp.1 i
  rw [hp.2,mul_zero,zero_mul] at hr
  exact ⟨hp.1,(mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right (hp.1.2.2 _))).resolve_left
    (h.2.2.1 i)⟩

theorem pairSum (h : P.Proper) {i : Fin 4} {p : Cells K} (hp : P.deleted i p) :
    p (i+1)*P.H i+p (i+2)*P.J i=0 := by
  exact (P.slack4 h.1 hp.1.2.1 i).symm.trans hp.2

theorem parallelEmpty (h : P.Proper) {i : Fin 4} {p : Cells K} (hp : P.deleted i p) :
    det (P.w i) (P.w (i+2)) ≠ 0 := by
  intro e
  have e' : det (P.w (i+2)) (P.w (i+2+2))=0 := by
    rw [show i+2+2=i by fin_cases i <;> decide]
    unfold det at e ⊢
    linear_combination -e
  have zero (j : Fin 4) (d : P.deleted j p) (g : det (P.w j) (P.w (j+2))=0) :
      p (j+1)+p (j+2)=0 := by
    have he : P.J j=P.H j :=
      sub_eq_zero.mp (not_not.mp (fun u => (P.finitePair h j).mp u g))
    have t := P.pairSum h d
    rw [he,← add_mul] at t
    exact (mul_eq_zero.mp t).resolve_right (h.2.2.2.1 j)
  have a := zero i hp e
  have b := zero (i+2) (P.oppDeleted h hp) e'
  have c := hp.1.2.1
  rw [sum4] at c
  apply one_ne_zero (α := K)
  fin_cases i <;> norm_num at a b <;> linear_combination a+b-c

theorem cycBackward (h : P.Proper) (i : Fin 4) (p : Cells K)
    (a : p (i+1)*P.H i+p (i+2)*P.J i=0)
    (b : p (i+3)*P.H (i+2)+p i*P.J (i+2)=0) : quad P.ratio p := by
  have e : P.k i*P.J (i+2)=P.k (i+1)*P.H i := by
    unfold H J
    rw [show i+2+2=i by fin_cases i <;> decide]
    exact P.edgeStep h.1 i
  have f : P.k (i+2)*P.J i=P.k (i+3)*P.H (i+2) := by
    have g := P.edgeStep h.1 (i+2)
    rw [show i+2+2=i by fin_cases i <;> decide,show i+2+1=i+3 by fin_cases i <;> decide] at g
    unfold H J
    rw [show i+2+1=i+3 by fin_cases i <;> decide]
    exact g
  have q : P.k (i+1)*P.k (i+3)*(p i*p (i+2)) =
      P.k i*P.k (i+2)*(p (i+1)*p (i+3)) := by
    have x : P.k (i+1)*p (i+2)*P.J i = -P.k i*p (i+1)*P.J (i+2) := by
      linear_combination P.k (i+1)*a+p (i+1)*e
    have y : P.k (i+3)*p i*P.J (i+2) = -P.k (i+2)*p (i+3)*P.J i := by
      linear_combination P.k (i+3)*b+p (i+3)*f
    apply mul_right_cancel₀ (mul_ne_zero (h.2.2.2.2 i) (h.2.2.2.2 (i+2)))
    linear_combination P.k (i+3)*p i*P.J (i+2)*x - P.k i*p (i+1)*P.J (i+2)*y
  have h1 := h.2.2.1 1
  have h3 := h.2.2.1 3
  unfold quad ratio
  field_simp
  fin_cases i <;> norm_num at q <;> first | linear_combination q | linear_combination -q

def pairLine (i : Fin 4) (t : K) : Cells K :=
  fun j => ![-(1-t)*P.H (i+2)/(P.J (i+2)-P.H (i+2)),t*P.J i/(P.J i-P.H i),
    -t*P.H i/(P.J i-P.H i),(1-t)*P.J (i+2)/(P.J (i+2)-P.H (i+2))] (j-i)

theorem lineCells (i : Fin 4) (t : K) :
    let p := P.pairLine i t
    p i = -(1-t)*P.H (i+2)/(P.J (i+2)-P.H (i+2)) ∧
    p (i+1) = t*P.J i/(P.J i-P.H i) ∧
    p (i+2) = -t*P.H i/(P.J i-P.H i) ∧
    p (i+3) = (1-t)*P.J (i+2)/(P.J (i+2)-P.H (i+2)) := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩
