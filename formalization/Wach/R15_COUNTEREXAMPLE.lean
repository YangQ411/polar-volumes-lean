import Wach.MatrixChart
import Wach.R14_WITNESS
noncomputable section
namespace Wach
open Table
namespace Chamber
variable (a b c d : ℝ)

/-- The two columns below the target slope are numbered 0 and 2.
    All first components are positive, as on the generic positive chart. -/
def matrixFiber (m n : Cells ℝ) (r s : ℝ) (x : Cells ℝ) : Prop :=
  (∑ i, m i*x i)=r ∧ (∑ i, n i*x i)=s

def scaled (m : Cells ℝ) (r : ℝ) (x : Cells ℝ) : Cells ℝ := fun i => m i*x i/r

theorem transfer (m n : Cells ℝ) (r s : ℝ) (hm : ∀ i, 0 < m i) (hr : 0 < r)
    (h0 : n 0 / m 0 = s/r-a) (h1 : n 1 / m 1=s/r+b)
    (h2 : n 2 / m 2 = s/r-c) (h3 : n 3 / m 3=s/r+d) (x : Cells ℝ) :
    matrixFiber m n r s x ↔ fiber a b c d (scaled m r x) := by
  rw [div_eq_iff (hm 0).ne'] at h0
  rw [div_eq_iff (hm 1).ne'] at h1
  rw [div_eq_iff (hm 2).ne'] at h2
  rw [div_eq_iff (hm 3).ne'] at h3
  unfold matrixFiber fiber scaled total
  rw [Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four,h0,h1,h2,h3]
  have h := hr.ne'
  field_simp
  constructor
  · rintro ⟨g,f⟩
    refine ⟨g,?_⟩
    apply mul_left_cancel₀ h
    linear_combination s*g-f
  · rintro ⟨g,f⟩
    exact ⟨g,by linear_combination s*g-r*f⟩
end Chamber

theorem real_two (Q : Frame ℝ 4) (h : Q.Genuine) (hp : ¬Q.hasParallel) :
    let P := Q.complexFrame
    P.dataTest (fun _ => 1) ≠ 0 ∧
    ∀ u, P.dataTest u ≠ 0 →
      {p | P.modelOpen p ∧ crit P.ratio u p}.encard = 2 ∧
      {x | P.paramCrit u x}.encard = 2 := by
  intro P
  obtain ⟨g,a⟩ := R14_CLASSIFICATION Q h Complex.ofRealHom
  refine ⟨g,fun u hu => ?_⟩
  have e : Q.forecast=2 := by simp [Frame.forecast,hp]
  have b := a u hu
  rw [e] at b
  have m (p) : P.modelOpen p ↔ openPoint P.ratio p := (model_quad Q h p).2
  simp_rw [m]
  simpa [P,Frame.complexFrame] using b

open Chamber

open MatrixChart in
def matrixVerdict : Prop :=
  IsOpen {U | good U} ∧ good sample ∧
  ∀ T, good T →
    let B := Q T
    let C := B.complexFrame
    Realization T ∧ B.Genuine ∧ ¬B.hasParallel ∧
    C.dataTest (fun _ => 1) ≠ 0 ∧
    (∀ u, C.dataTest u ≠ 0 →
      {p | C.modelOpen p ∧ crit C.ratio u p}.encard = 2 ∧
      {x | C.paramCrit u x}.encard = 2) ∧
    C.rationalImage ≠ {p | C.modelOpen p}

open MatrixChart in
theorem matrix_chamber : matrixVerdict := by
  refine ⟨chamber_open,sample_good,?_⟩
  intro T ht B C
  obtain ⟨ha,hb,hc,hd,h02,h13⟩ := facts T ht
  have h : B.Genuine := genuine _ _ _ _ ha hb hc hd
  have hp : ¬B.hasParallel := nonparallel _ _ _ _ h02 h13
  obtain ⟨g,f⟩ := real_two B h hp
  refine ⟨realization T ht,h,hp,g,f,?_⟩
  intro eq
  apply hp
  exact Or.inl ((R15_IMAGE B h).2.2.2.mp eq 0)

theorem R15_COUNTEREXAMPLE (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h02 : a ≠ c) (h13 : b ≠ d) :
    let Q := polygon a b c d
    let P := Q.complexFrame
    matrixVerdict ∧
    (∀ (m n : Cells ℝ) (r s : ℝ), (∀ i, 0 < m i) → 0 < r →
      n 0 / m 0 = s/r-a → n 1 / m 1=s/r+b →
      n 2 / m 2 = s/r-c → n 3 / m 3=s/r+d → ∀ x,
      matrixFiber m n r s x ↔ fiber a b c d (scaled m r x)) ∧
    Q.Genuine ∧ ¬Q.hasParallel ∧
    (∀ z, fiber a b c d z ↔ z=point a b c d (z 0,z 1)) ∧
    P.dataTest (fun _ => 1) ≠ 0 ∧
    (∀ u, P.dataTest u ≠ 0 →
      {p | P.modelOpen p ∧ crit P.ratio u p}.encard = 2 ∧
      {x | P.paramCrit u x}.encard = 2) ∧
    P.rationalImage ≠ {p | P.modelOpen p} ∧ (2:ℕ) ≠ 2*4^2+16-11*4 := by
  intro Q P
  have h := genuine a b c d ha hb hc hd
  have hp := nonparallel a b c d h02 h13
  obtain ⟨g,f⟩ := real_two Q h hp
  refine ⟨matrix_chamber,transfer a b c d,h,hp,slack_map a b c d hc hd,g,f,?_,by decide⟩
  intro eq
  apply hp
  exact Or.inl ((R15_IMAGE Q h).2.2.2.mp eq 0)
end Wach

