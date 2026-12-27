import Results.BoundaryComparison

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (i j : ι)

def rest := (Finset.univ.erase i).erase j
def chartRows := Residual.rows F z * linearPart T.symm

def referencePart (t : Plane) : Mat₂ := Matrix.of fun a b =>
  ∑ l ∈ rest i j, chartRows F z T l a * (Residual.labels v z (fromCorner T q₀ t) l)⁻¹ *
    chartRows F z T l b

def remainder (k : Plane → Plane) (t : Plane) : Mat₂ :=
  referencePart v F z T q₀ i j t + inCorner T (dualMatrix k (fromCorner T q₀ t))

def Matches : Prop := ∀ q, Residual.labels v z q i = corner T q₀ q 0 ∧
    Residual.labels v z q j = corner T q₀ q 1

include hv in
omit [Fintype ι] [DecidableEq ι] in
theorem chartRows_spec (l : ι) (a : Fin 2) :
    chartRows F z T l a =
    Residual.labels v z (fromCorner T q₀ (Pi.single a 1)) l - Residual.labels v z q₀ l := by
  simp [chartRows,Residual.rows,Matrix.mul_apply,linearPart,LinearMap.toMatrix'_apply,
    Residual.labels,hv,lift,fromCorner,dot,Fin.sum_univ_two]
  ring

include hv in
theorem reference_split (hij : i ≠ j) (hm : Matches v z T q₀ i j)
    (t : Plane) (hq : fromCorner T q₀ t ∈ interior (body v z)) :
    inCorner T (dualMatrix (Reference.g v F z) (fromCorner T q₀ t)) =
    (diagonal t)⁻¹ + referencePart v F z T q₀ i j t := by
  let q := fromCorner T q₀ t
  have em : dualMatrix (Reference.g v F z) q =
      Residual.M (Residual.rows F z) (Residual.labels v z q) := by
    ext a b
    have e := Residual.hessian_action v F z hv q hq (Pi.single b 1)
    rw [Matrix.mulVec_single_one] at e
    exact (congrFun e a).symm
  have eN : inCorner T (dualMatrix (Reference.g v F z) q) =
      Residual.M (chartRows F z T) (Residual.labels v z q) := by
    rw [em,inCorner,Residual.M,Residual.M,chartRows,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hi : Residual.labels v z q i = t 0 := by simpa [q,corner,fromCorner] using (hm q).1
  have hj : Residual.labels v z q j = t 1 := by simpa [q,corner,fromCorner] using (hm q).2
  have di : t 0 ≠ 0 := hi ▸ (Residual.labels_pos v F z q hq hv i).ne'
  have dj : t 1 ≠ 0 := hj ▸ (Residual.labels_pos v F z q hq hv j).ne'
  have ed : (diagonal t)⁻¹ = diagonal (fun a => (t a)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    have he : (fun a => (t a)⁻¹ * t a) = (1:Plane) := by
      ext a
      fin_cases a <;> simp [di,dj]
    rw [he]
    exact Matrix.diagonal_one
  have ei (a) : chartRows F z T i a = (Pi.single a (1:ℝ) : Plane) 0 := by
    rw [chartRows_spec v F z hv T q₀, (hm _).1, (hm _).1]
    simp [corner,fromCorner]
  have ej (a) : chartRows F z T j a = (Pi.single a (1:ℝ) : Plane) 1 := by
    rw [chartRows_spec v F z hv T q₀, (hm _).2, (hm _).2]
    simp [corner,fromCorner]
  rw [eN,ed]
  ext a b
  simp only [Residual.M,Residual.W,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.add_apply,referencePart,Matrix.of_apply,rest]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)]
  rw [ei,ei,ej,ej,hi,hj,← add_assoc]
  congr 1
  fin_cases a <;> fin_cases b <;> simp

include hv in
theorem corrected_split (hij : i ≠ j) (hm : Matches v z T q₀ i j)
    (k : Plane → Plane) (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)
    (t : Plane) (hq : fromCorner T q₀ t ∈ interior (body v z)) :
    inCorner T (dualMatrix (Weight.grad v F z k) (fromCorner T q₀ t)) =
    (diagonal t)⁻¹ + remainder v F z T q₀ i j k t := by
  rw [remainder,← add_assoc,← reference_split v F z hv T q₀ i j hij hm t hq]
  have e : dualMatrix (Weight.grad v F z k) (fromCorner T q₀ t) =
      dualMatrix (Reference.g v F z) (fromCorner T q₀ t) + dualMatrix k (fromCorner T q₀ t) := by
    unfold dualMatrix
    rw [Weight.hessian v F z k hv dk _ hq]
    ext a b
    rfl
  rw [e,inCorner,inCorner,inCorner,Matrix.mul_add,Matrix.add_mul]

#print axioms corrected_split
end PolarVolumes.LocalLift
