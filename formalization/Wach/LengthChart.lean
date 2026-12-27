import Wach.LengthSystem
import Wach.Adjoint
noncomputable section
namespace Wach.Frame
open Length
variable {K : Type*} [Field K] (P : Frame K 4)

def atSlacks (i j : Fin 4) (u v : K) : Pt K :=
  (((u-P.c i)*(P.w j).2-(v-P.c j)*(P.w i).2)/det (P.w i) (P.w j),
    ((v-P.c j)*(P.w i).1-(u-P.c i)*(P.w j).1)/det (P.w i) (P.w j))

def crossing (i j : Fin 4) := P.atSlacks i j 0 0
def du (i j k : Fin 4) := det (P.w k) (P.w j)/det (P.w i) (P.w j)
def dv (i j k : Fin 4) := det (P.w i) (P.w k)/det (P.w i) (P.w j)

theorem slack_inv {i j : Fin 4} (hd : det (P.w i) (P.w j) ≠ 0) (u v : K) :
    P.slack (P.atSlacks i j u v) i = u ∧ P.slack (P.atSlacks i j u v) j = v := by
  unfold slack dot atSlacks
  dsimp only
  constructor <;> field_simp <;> unfold det <;> ring

theorem inv_slack {i j : Fin 4} (hd : det (P.w i) (P.w j) ≠ 0) (x : Pt K) :
    P.atSlacks i j (P.slack x i) (P.slack x j) = x := by
  unfold slack dot atSlacks
  apply Prod.ext <;> dsimp only <;> field_simp <;> unfold det <;> ring

theorem slack_affine {i j : Fin 4} (hd : det (P.w i) (P.w j) ≠ 0) (k : Fin 4) (u v : K) :
    P.slack (P.atSlacks i j u v) k =
    P.slack (P.crossing i j) k + P.du i j k*u + P.dv i j k*v := by
  unfold crossing slack dot atSlacks du dv
  dsimp only
  field_simp
  unfold det
  ring

theorem neighbor_det (h : P.Proper) (i : Fin 4) : det (P.w i) (P.w (i+1)) ≠ 0 :=
  right_ne_zero_of_mul (h.2.2.1 i : P.sense*det (P.w i) (P.w (i+1)) ≠ 0)

theorem vertex_crossing (h : P.Proper) (i : Fin 4) : P.crossing i (i+1) = P.v i := by
  have e := P.inv_slack (P.neighbor_det h i) (P.v i)
  rw [(h.1 i).1,(h.1 i).2] at e
  exact e

theorem noTriple (h : P.Proper) (i : Fin 4) (x : Pt K)
    (a : P.slack x i = 0) (b : P.slack x (i+1) = 0) :
    P.slack x (i+2) ≠ 0 ∧ P.slack x (i+3) ≠ 0 := by
  have e := P.inv_slack (P.neighbor_det h i) x
  rw [a,b] at e
  rw [← e, ← show P.crossing i (i+1) = P.atSlacks i (i+1) 0 0 from rfl, P.vertex_crossing h i]
  have e₂ := h.2.2.2.2 (i+2)
  have e₃ := h.2.2.2.1 (i+3)
  unfold J at e₂
  unfold H at e₃
  rw [show i+2+2=i by fin_cases i <;> decide] at e₂
  rw [show i+3+1=i by fin_cases i <;> decide] at e₃
  exact ⟨e₂,e₃⟩

theorem opposite_units (h : P.Proper) (i : Fin 4)
    (hd : det (P.w i) (P.w (i+2)) ≠ 0) :
    P.slack (P.crossing i (i+2)) (i+1) ≠ 0 ∧ P.slack (P.crossing i (i+2)) (i+3) ≠ 0 := by
  obtain ⟨a,b⟩ := P.slack_inv hd 0 0
  constructor
  · exact fun e => (P.noTriple h i _ a e).1 b
  · intro e
    have b' := (P.noTriple h (i+2) _ b (by
      rw [show i+2+1=i+3 by fin_cases i <;> decide]; exact e)).1
    rw [show i+2+2=i by fin_cases i <;> decide] at b'
    exact b' a

abbrev Residues (K : Type*) := K × (Fin 4 → K)

/-- Coefficients and ordered weights in u=L_i,v=L_j. The numerator uses decomposeA at i. -/
def localPair (w : Residues K) (i j k : Fin 4) : Length.System K where
  n := P.beta i * P.slack (P.crossing i j) (i+2)
  A := P.alpha i + P.beta i * P.du i j (i+2)
  C := P.beta i * P.dv i j (i+2)
  t := P.slack (P.crossing i j) k
  e := P.du i j k
  f := P.dv i j k
  w := P.slack (P.crossing i j) (i+3)
  p := P.du i j (i+3)
  r := P.dv i j (i+3)
  q := w.1
  a := w.2 i
  b := w.2 j
  c := w.2 k
  d := w.2 (i+3)

theorem coordinates (h : P.Proper) {i j : Fin 4} (hd : det (P.w i) (P.w j) ≠ 0)
    (w : Residues K) (k : Fin 4) (u v : K) :
    let x := P.atSlacks i j u v
    let S := P.localPair w i j k
    P.slack x i = u ∧ P.slack x j = v ∧ P.slack x k = S.T u v ∧
    P.slack x (i+3) = S.W u v ∧ P.A x = S.N u v := by
  intro x S
  obtain ⟨a,b⟩ := P.slack_inv hd u v
  refine ⟨a,b,?_,?_,?_⟩
  · simpa [S,localPair,Length.System.T] using P.slack_affine hd k u v
  · simpa [S,localPair,Length.System.W] using P.slack_affine hd (i+3) u v
  · rw [P.decomposeA h.1 x i,a,P.slack_affine hd (i+2)]
    simp [S,localPair,Length.System.N]
    ring

def vertexPair (w : Residues K) (i : Fin 4) := P.localPair w i (i+1) (i+2)
def oppositePair (w : Residues K) (i : Fin 4) := P.localPair w i (i+2) (i+1)

theorem vertexLength (h : P.Proper) (w : Residues K) (i : Fin 4)
    (ha : w.2 i ≠ 0) (hb : w.2 (i+1) ≠ 0) :
    (P.vertexPair w i).lengthAtZero 1 := by
  obtain ⟨a,b⟩ := P.noTriple h i _ (h.1 i).1 (h.1 i).2
  apply Length.System.adjacent <;>
    simp [vertexPair,localPair,P.vertex_crossing h,a,b,ha,hb,(P.coefficients_ne h i).2]

theorem opposite_coeff (w : Residues K) (i : Fin 4) (hd : det (P.w i) (P.w (i+2)) ≠ 0) :
    (P.oppositePair w i).n = 0 ∧ (P.oppositePair w i).A = P.alpha i ∧
    (P.oppositePair w i).C = P.beta i := by
  have hv := (P.slack_inv hd 0 0).2
  have he : det (P.w (i+2)) (P.w (i+2)) = 0 := by unfold det; ring
  simp [oppositePair,localPair,crossing,hv,du,dv,he,div_self hd]

theorem oppositeLength (h : P.Proper) (w : Residues K) (i : Fin 4)
    (hd : det (P.w i) (P.w (i+2)) ≠ 0) (ha : w.2 i ≠ 0)
    (hb : w.2 (i+2) ≠ 0) (hq : w.1 ≠ 0) :
    (w.1 ≠ w.2 i + w.2 (i+2) → (P.oppositePair w i).lengthAtZero 4) ∧
    (w.1 = w.2 i + w.2 (i+2) → (P.oppositePair w i).test ≠ 0 →
      (P.oppositePair w i).lengthAtZero 5) := by
  obtain ⟨hn,hA,hC⟩ := P.opposite_coeff w i hd
  obtain ⟨ht,hw⟩ := P.opposite_units h i hd
  obtain ⟨a,b⟩ := P.coefficients_ne h i
  exact (P.oppositePair w i).opposite hn ht hw ha hb (hA ▸ a) (hC ▸ b) hq

end Wach.Frame