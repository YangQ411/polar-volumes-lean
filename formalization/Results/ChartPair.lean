import Results.BoundaryRemainder

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (hg : GoodCone.good v F.next)

include hv hz hg in
theorem chart_pair (q : Plane) (hq : q ∈ body v z) :
    ∃ (i j : ι) (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane), i ≠ j ∧ Matches v z T q₀ i j ∧
      ∀ l ∈ rest i j, 0 < Residual.labels v z q l := by
  have hn : lift z q ≠ 0 := by
    intro h
    have ey : q = 0 := congrArg Prod.snd h
    simp [lift,ey,dot] at h
  obtain ⟨i,w,_,hi⟩ := hg (lift z q) hq hn
  have hw := Residual.adjacent F z i hz
  change 0 < wedge (F.p i - z) (F.p (F.next i) - z) at hw
  have hij : i ≠ F.next i := by
    intro h
    rw [← h] at hw
    simp [wedge,mul_comm] at hw
  let A : Mat₂ := Matrix.of ![F.p i - z, F.p (F.next i) - z]
  have hd : 0 < A.det := by
    rw [Matrix.det_fin_two]
    simpa [A,wedge] using hw
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.ne')
  have hb : Function.Bijective (Matrix.toLin' A) :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  let T := LinearEquiv.ofBijective (Matrix.toLin' A) hb
  let q₀ := T.symm (fun _ => -(1/3 : ℝ))
  have hc (x : Plane) : corner T q₀ x = A *ᵥ x - (fun _ => -(1/3 : ℝ)) := by
    rw [corner,map_sub,show T q₀ = _ from T.apply_symm_apply _]
    rfl
  refine ⟨i,F.next i,T,q₀,hij,?_,?_⟩
  · intro x
    rw [hc]
    constructor <;> simp [Residual.labels,hv,lift,dot,A,mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  · intro l hl
    refine lt_of_le_of_ne (show 0 ≤ Residual.labels v z q l from hq l) ?_
    intro he
    simp only [rest, Finset.mem_erase] at hl
    exact (hi l he.symm).elim hl.2.1 hl.1

#print axioms chart_pair
end PolarVolumes.LocalLift
