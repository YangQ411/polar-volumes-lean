import Wach.LengthChart
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace Wach.Frame
open MvPolynomial
variable {K : Type*} [Field K] (P : Frame K 4)

/-- Independent weights are evaluated in coordinates (q,b₀,b₁,b₂,b₃). -/
def freeCoords (y : Fin 5 → K) : Residues K := (y 0,fun i => y i.succ)

def freePoly (K : Type*) [Field K] : MvPolynomial (Fin 5) K :=
  X 0 * ∏ i : Fin 4, X i.succ * (X 0 - (X i.succ + X (i+2 : Fin 4).succ))

def scalarTest (w : Residues K) :=
  w.1 * ∏ i : Fin 4, w.2 i * (w.1 - (w.2 i + w.2 (i+2)))

theorem free_eval (y : Fin 5 → K) :
    eval y (freePoly K) = scalarTest (freeCoords y) := by
  simp [freePoly,scalarTest,freeCoords]

theorem free_witness : scalarTest ((1 : K), fun _ => 1) ≠ 0 := by
  unfold scalarTest
  apply mul_ne_zero one_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp

abbrev Obs (K : Type*) [Field K] := MvPolynomial (Fin 4) K
def obsQ (K : Type*) [Field K] : Obs K := -(∑ i, X i)
def obsB (K : Type*) [Field K] (i : Fin 4) : Obs K := obsQ K + X (i-1) + X i

theorem evalQ (y : Fin 4 → K) : eval y (obsQ K) = (dataWeights y).1 := by
  simp [obsQ,dataWeights,total]
theorem evalB (y : Fin 4 → K) (i : Fin 4) : eval y (obsB K i) = (dataWeights y).2 i := by
  simp [obsB,obsQ,dataWeights,total]

def testPoly (i : Fin 4) : Obs K :=
  let S := P.oppositePair (0,fun _ => 0) i
  obsB K i*C S.C * (obsB K (i+1)*C S.e*C S.w + obsB K (i+3)*C S.p*C S.t) +
  obsB K (i+2)*C S.A * (obsB K (i+1)*C S.f*C S.w + obsB K (i+3)*C S.r*C S.t)

theorem evalTest (y : Fin 4 → K) (i : Fin 4) :
    eval y (P.testPoly i) = (P.oppositePair (dataWeights y) i).test := by
  simp [testPoly,evalB,Length.System.test,oppositePair,localPair]

def localDataPoly : Obs K :=
  obsQ K * ∏ i, obsB K i * P.testPoly i

theorem evalLocal (y : Fin 4 → K) :
    eval y P.localDataPoly =
      (dataWeights y).1 * ∏ i, (dataWeights y).2 i * (P.oppositePair (dataWeights y) i).test := by
  simp [localDataPoly,evalQ,evalB,evalTest]

def sample (K : Type*) [Field K] (i : Fin 4) : Fin 4 → K :=
  fun j => if j = i+2 then -1 else 0

theorem sampleEq (i : Fin 4) :
    let w := dataWeights (sample K i)
    w.1 = 1 ∧ w.2 i = 1 ∧ w.2 (i+1) = 1 ∧ w.2 (i+2) = 0 ∧ w.2 (i+3) = 0 := by
  fin_cases i <;> norm_num [sample,dataWeights,total,Fin.sum_univ_four] <;> simp [show (-1 : Fin 4) = 3 by decide]

theorem test_ne (h : P.Proper) (i : Fin 4) (hd : det (P.w i) (P.w (i+2)) ≠ 0) :
    P.testPoly i ≠ 0 := by
  have he : P.du i (i+2) (i+1) ≠ 0 := by
    apply div_ne_zero _ hd
    have d := P.neighbor_det h (i+1)
    rw [show i+1+1=i+2 by fin_cases i <;> decide] at d
    exact d
  have hw := (P.opposite_units h i hd).2
  have hc := (P.opposite_coeff (dataWeights (sample K i)) i hd).2.2
  have hb := (P.coefficients_ne h i).2
  obtain ⟨_,a,c,b,d⟩ := sampleEq (K := K) i
  intro hz
  have e := P.evalTest (sample K i) i
  rw [hz,map_zero,Length.System.test,hc] at e
  simp [oppositePair,localPair,a,b,c,d,hb,he,hw] at e

theorem localPoly_ne (h : P.Proper) (hd : ∀ i, det (P.w i) (P.w (i+2)) ≠ 0) :
    P.localDataPoly ≠ 0 := by
  unfold localDataPoly
  apply mul_ne_zero
  · intro hz
    have e := evalQ (sample K 0)
    rw [hz,map_zero,(sampleEq 0).1] at e
    exact zero_ne_one e
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply mul_ne_zero _ (P.test_ne h i (hd i))
    intro hz
    have e := evalB (sample K i) i
    rw [hz,map_zero,(sampleEq i).2.1] at e
    exact zero_ne_one e

theorem localData_ne [Infinite K] (h : P.Proper)
    (hd : ∀ i, det (P.w i) (P.w (i+2)) ≠ 0) (B : Obs K) (hB : B ≠ 0) :
    ∃ y, eval y P.localDataPoly ≠ 0 ∧ eval y B ≠ 0 := by
  by_contra! e
  apply mul_ne_zero (P.localPoly_ne h hd) hB
  apply MvPolynomial.funext
  intro y
  rw [map_zero,map_mul]
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (e y))

theorem resonantWeight (y : Fin 4 → K) (i : Fin 4) :
    (dataWeights y).1 = (dataWeights y).2 i + (dataWeights y).2 (i+2) := by
  fin_cases i <;> norm_num [dataWeights,total,Fin.sum_univ_four] <;>
    (try rw [show (-1 : Fin 4) = 3 by decide]) <;> ring

theorem lengthsFree (h : P.Proper) (hd : ∀ i, det (P.w i) (P.w (i+2)) ≠ 0)
    (w : Residues K) (hw : scalarTest w ≠ 0) (i : Fin 4) :
    (P.vertexPair w i).lengthAtZero 1 ∧ (P.oppositePair w i).lengthAtZero 4 := by
  unfold scalarTest at hw
  obtain ⟨hq,hw⟩ := mul_ne_zero_iff.mp hw
  have hb (j) := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hw j (Finset.mem_univ j))
  exact ⟨P.vertexLength h w i (hb i).1 (hb (i+1)).1,
    (P.oppositeLength h w i (hd i) (hb i).1 (hb (i+2)).1 hq).1 (sub_ne_zero.mp (hb i).2)⟩

theorem lengthsData (h : P.Proper) (hd : ∀ i, det (P.w i) (P.w (i+2)) ≠ 0)
    (y : Fin 4 → K) (hy : eval y P.localDataPoly ≠ 0) (i : Fin 4) :
    (P.vertexPair (dataWeights y) i).lengthAtZero 1 ∧
    (P.oppositePair (dataWeights y) i).lengthAtZero 5 := by
  rw [P.evalLocal] at hy
  obtain ⟨hq,hw⟩ := mul_ne_zero_iff.mp hy
  have hb (j) := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hw j (Finset.mem_univ j))
  exact ⟨P.vertexLength h _ i (hb i).1 (hb (i+1)).1,
    (P.oppositeLength h _ i (hd i) (hb i).1 (hb (i+2)).1 hq).2 (resonantWeight y i) (hb i).2⟩

end Wach.Frame