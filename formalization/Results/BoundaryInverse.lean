import Results.BoundaryFamily
import Results.BoundaryClearing

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

theorem inv_order {A B : Matrix Four Four ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (hle : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hi := ha.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)
  have hj := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same B⁻¹
  have h := hi.add hj
  have ea : (A⁻¹)ᴴ = A⁻¹ := ha.inv.isHermitian
  have eb : (B⁻¹)ᴴ = B⁻¹ := hb.inv.isHermitian
  have ua := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  have ub := isUnit_iff_ne_zero.mpr hb.det_pos.ne'
  rw [Matrix.conjTranspose_sub,ea,eb,Matrix.sub_mul,Matrix.nonsing_inv_mul _ ua,
    Matrix.mul_sub B⁻¹ B A,Matrix.nonsing_inv_mul _ ub,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ua,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul] at h
  rw [Matrix.le_iff]
  convert h using 1
  abel

theorem scalar_inv {A : Matrix Four Four ℝ} (ha : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),inv_smul_smul₀ hc.ne']

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {i j : ι} {D : Set Plane}
    (P : Patch v z T q₀ i j D)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)
variable [Nonempty ι]
    (U V : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (hV : V.g = Reference.g v F z)

include hv P dk hU hV in
theorem Patch.inverse_family {f g : Plane → ℝ} {B R : ℝ}
    (hz : z ∈ interior F.body) (hg : GoodCone.good v F.next)
    (A : Primal (body v z) f U.q) (G : Primal (body v z) g V.q)
    (h : Gap.Trace.Estimate f g B R)
    (w : Polar) (hw : y w ∈ D) :
    let S₀ := referencePart v F z T q₀ i j
    let S := remainder v F z T q₀ i j k
    ((1/B)/(R*B)) • (block (L w) (S₀ (y w)))⁻¹ ≤ (block (L w) (S (y w)))⁻¹ ∧
    (block (L w) (S (y w)))⁻¹ ≤ ((R*B)/(1/B)) • (block (L w) (S₀ (y w)))⁻¹ := by
  intro S₀ S
  have hd := disc_from_comparison hv hz U V hV A G h dk hU hg
  have ha := P.positive hv dk hd U hU w hw
  have hk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) q :=
    fun _ _ => contDiffAt_const
  have hd' : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) q := by
    have ef : fderiv ℝ (fun _ : Plane => (0:Plane)) = (fun _ : Plane => (0 : Plane →L[ℝ] Plane)) := by
      funext q
      simp
    rw [ef]
    exact Weight.reference_pos v F z hv hz hg
  have he : V.g = Weight.grad v F z (fun _ => 0) := by
    funext q
    simp [hV,Weight.grad]
  have hb : (block (L w) (S₀ (y w))).PosDef := by
    have hx := P.positive hv hk hd' V he w hw
    simpa [S₀,remainder,inCorner,dualMatrix] using hx
  have hc := P.family hv dk U V hU hV hz A G h w hw
  have hp := Gap.Trace.factor_pos U V A G h
  have hl := div_pos (one_div_pos.mpr h.1) hp
  have hu := div_pos hp (one_div_pos.mpr h.1)
  have e := inv_order ha (hb.smul hu) hc.2
  have e' := inv_order (hb.smul hl) ha hc.1
  rw [scalar_inv hb hu,inv_div] at e
  rw [scalar_inv hb hl,inv_div] at e'
  exact ⟨e,e'⟩

#print axioms inv_order
#print axioms Patch.inverse_family
end PolarVolumes.LocalLift
