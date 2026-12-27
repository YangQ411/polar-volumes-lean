import Wach.Fibers
import Wach.R14_DOMINANCE
import Wach.R13_STATISTICAL_OPEN
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace Wach
open Table
namespace Frame
variable {K : Type*} [Field K] (P : Frame K 4)

theorem ontoCriterion [CharZero K] (h : P.Proper) :
    (∀ p, openPoint P.ratio p → ∃ x, P.Valid x ∧ P.prob x=p) ↔
      ∀ i, det (P.w i) (P.w (i+2))=0 := by
  constructor
  · intro e i
    by_contra hd
    have d := (P.deleted_iff h i _).mpr ⟨hd,2,by norm_num,by norm_num,rfl⟩
    exact ((P.image h.1 h.2.2.1 _).mp (e _ d.1)).2 i d.2
  · intro e p hp
    exact (P.image h.1 h.2.2.1 p).mpr ⟨hp,fun i he =>
      P.parallelEmpty h (i := i) ⟨hp,he⟩ (e i)⟩

theorem complement (h : P.Proper) {p : Cells K} (hp : openPoint P.ratio p) :
    (¬∃ x, P.Valid x ∧ P.prob x=p) ↔ P.deleted 0 p ∨ P.deleted 1 p := by
  rw [P.image h.1 h.2.2.1]
  constructor
  · intro he
    by_contra hne
    apply he
    refine ⟨hp,fun i e => ?_⟩
    have a : P.deleted i p := ⟨hp,e⟩
    have b := P.oppDeleted h a
    apply hne
    fin_cases i
    · exact Or.inl a
    · exact Or.inr a
    · exact Or.inl b
    · exact Or.inr b
  · rintro (a|b) ⟨_,g⟩
    · exact g _ a.2
    · exact g _ b.2

theorem disjointLines (h : P.Proper) {p : Cells K} (a : P.deleted 0 p) (b : P.deleted 1 p) :
    False := by
  obtain ⟨g,f⟩ := P.cramer h.1 (P.bary p) 0
  have e : P.bary p=P.v 0 := by
    have t := h.2.2.1 0
    rw [show (0:Fin 4)+1=1 by decide,b.2,a.2] at g f
    simp [t,sub_eq_zero] at g f
    exact Prod.ext g.symm f.symm
  have m := (P.oppDeleted h a).2
  rw [e] at m
  exact h.2.2.2.2 2 m

end Frame

variable (Q : Frame ℝ 4)

theorem model_quad (h : Q.Genuine) (p : Cells ℂ) :
    let P := Q.complexFrame
    (ConeClosure Q.realImage p ↔ quad P.ratio p) ∧
    (P.modelOpen p ↔ openPoint P.ratio p) := by
  intro P
  obtain ⟨x,hx⟩ := Q.inside_exists h
  obtain ⟨z,hz,_⟩ := Q.real_subset h (show (fun i => (Q.prob x i : ℂ)) ∈ Q.realImage from ⟨x,hx,rfl⟩)
  obtain ⟨a,b,_⟩ := R14_DOMINANCE P (Q.map_incident Complex.ofRealHom h.incident)
    (Q.complex_k h) ⟨z,hz⟩ p
  refine ⟨(Q.cone_eq h p).trans a,?_⟩
  unfold Frame.modelOpen openPoint
  rw [b,and_assoc]

theorem R15_IMAGE (h : Q.Genuine) :
    let P := Q.complexFrame
    (∀ p, P.modelOpen p ↔ openPoint P.ratio p) ∧
    (∀ p, p ∈ P.rationalImage ↔ P.modelOpen p ∧ ∀ i, P.slack (P.bary p) i ≠ 0) ∧
    (∀ p, P.modelOpen p → (p ∉ P.rationalImage ↔ P.deleted 0 p ∨ P.deleted 1 p)) ∧
    (P.rationalImage = {p | P.modelOpen p} ↔ ∀ i, det (Q.w i) (Q.w (i+2))=0) := by
  intro P
  have a : P.Proper := Frame.proper_map Q h Complex.ofRealHom
  have m := fun p => (model_quad Q h p).2
  refine ⟨m,fun p => ?_, fun p hp => P.complement a ((m p).mp hp),?_⟩
  · rw [m]
    exact P.image a.1 a.2.2.1 p
  have ed (i) : det (P.w i) (P.w (i+2)) = 0 ↔ det (Q.w i) (Q.w (i+2)) = 0 := by
    rw [← Complex.ofReal_eq_zero]
    simp [P,Frame.complexFrame,Frame.map,det]
  simp_rw [← ed]
  rw [← P.ontoCriterion a]
  constructor
  · intro e p hp
    have : p ∈ P.rationalImage := by rw [e]; exact (m p).mpr hp
    exact this
  · intro e
    ext p
    exact ⟨fun hp => (m p).mpr ((P.image a.1 a.2.2.1 p).mp hp).1,
      fun hp => e _ ((m p).mp hp)⟩
end Wach
