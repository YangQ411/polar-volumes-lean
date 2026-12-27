import Results.InterpolationBound
import Results.PathFirst

noncomputable section
namespace PolarVolumes.Residual
open Matrix Set Area GoodCone Transverse Transverse.Label
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Vec) (F : Fan ι) (z : Plane)

/-- The unscaled affine labels of the two path estimates. -/
def labels (q : Plane) (i : ι) : ℝ := form (v i) (lift z q)
def rows : Matrix ι (Fin 2) ℝ := Matrix.of (fun i => F.p i - z)

omit [DecidableEq ι] in
theorem adjacent [Nonempty ι] (i : ι) (hz : z ∈ interior F.body) :
    0 < wedge ((rows F z).row i) ((rows F z).row (F.next i)) := by
  have h := Input.Reference.wedge_next F z i
  have a := (F.interior_iff _).mp hz i
  change 0 < wedge (F.p i - z) (F.p (F.next i) - z)
  simp only [wedge, normal, Pi.smul_apply, smul_eq_mul] at h ⊢
  linarith

theorem independent [Nonempty ι] (hz : z ∈ interior F.body) (hg : good v F.next)
    (q : Plane) (hq : q ∈ body v z) :
    active (rows F z) (labels v z q) := by
  have hn : lift z q ≠ 0 := by
    intro h
    have ey : q = 0 := congrArg Prod.snd h
    simp [lift,ey,dot] at h
  obtain ⟨i,w,_,hi⟩ := hg (lift z q) hq hn
  let a : Fin 2 → ι := ![i,F.next i]
  have hd : LinearIndependent ℝ ((rows F z).row ∘ a) := by
    have hw := adjacent F z i hz
    rw [linearIndependent_fin2]
    simp only [Function.comp_apply,a,Matrix.cons_val_one,Matrix.cons_val_zero]
    constructor
    · intro e
      rw [e] at hw
      simp [wedge] at hw
    · intro t e
      rw [← e] at hw
      simp only [wedge, Pi.smul_apply, smul_eq_mul] at hw
      linarith
  let g : {j // labels v z q j = 0} → Fin 2 := fun j => if j.val = i then 0 else 1
  have hq' (j : {j // labels v z q j = 0}) : a (g j) = j.val := by
    unfold g
    split_ifs with h
    · exact h.symm
    · exact ((hi _ j.property).resolve_left h).symm
  have hin : Function.Injective g := by
    intro j k h
    exact Subtype.ext ((hq' j).symm.trans ((congrArg a h).trans (hq' k)))
  simpa only [active, Function.comp_def,hq'] using hd.comp g hin

variable (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
include hv in
omit [DecidableEq ι] in
theorem full_rank (hk : IsCompact (body v z)) : Function.Injective (rows F z).mulVec := by
  intro d e h
  by_contra hn
  obtain ⟨i,hi⟩ := Input.Reference.spans v F z hv hk (d-e) (sub_ne_zero.mpr hn)
  apply hi
  have hm := congrFun h i
  simp only [rows, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two] at hm
  simp only [normal, dot, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hm ⊢
  linarith

include hv in
theorem hessian_action (q : Plane) (hq : q ∈ interior (body v z)) (d : Plane) :
    M (rows F z) (labels v z q) *ᵥ d = fderiv ℝ (Input.Reference.g v F z) q d := by
  rw [Input.Reference.matrix v F z hv q hq,M, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, W, Matrix.diagonal_apply,
    ite_mul, zero_mul, smul_apply, sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [labels, ℓ, outer, normal, rows, cot_apply, dot, Fin.sum_univ_two]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem labels_continuous : Continuous (labels v z) := by
  unfold labels form lift dot
  fun_prop

omit [DecidableEq ι] in
theorem labels_pos (q : Plane) (hq : q ∈ interior (body v z))
    (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2) (i : ι) :
    0 < labels v z q i := by
  have h := signs v F z hv hq i
  unfold labels
  unfold ℓ at h
  linarith

/-- The pointwise residual and normalized inverse columns have a common
bound depending only on the fan and center. -/
def Bounded (v : ι → Vec) (F : Fan ι) (z : Plane) :=
  ∃ C : ℝ, 0 < C ∧ ∀ q ∈ interior (body v z),
    (∀ i j, |R (rows F z) (labels v z q) i j| ≤ C) ∧
    (∀ k i, |((M (rows F z) (labels v z q))⁻¹ * (rows F z)ᵀ) k i / labels v z q i| ≤ C)

include hv in
theorem bounded [Nonempty ι] (hz : z ∈ interior F.body) (hg : good v F.next) :
    Bounded v F z := by
  have hk := Transverse.compact F v hv z hz
  have ha := independent v F z hz hg
  have hr := full_rank v F z hv hk
  have hc := (labels_continuous v z).continuousOn (s := body v z)
  obtain ⟨C,hC,h⟩ := uniform_entries _ hk hc ha hr
  obtain ⟨D,_,g⟩ := uniform_columns _ hk hc ha hr
  refine ⟨max C D, lt_max_of_lt_left hC, ?_⟩
  intro q hq
  have hp := labels_pos v F z q hq hv
  exact ⟨fun i j => (h q (interior_subset hq) hp i j).trans (le_max_left _ _),
    fun k i => (g q (interior_subset hq) hp k i).trans (le_max_right _ _)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem pentagon (hz : z ∈ interior PentagonGeometry.fan.body) :
    Bounded PentagonToric.ray PentagonGeometry.fan z := by
  refine bounded _ _ _ GoodCone.Pentagon.dual_eq hz ?_
  rw [show PentagonGeometry.fan.next = PentagonToric.nextIndex by funext i; fin_cases i <;> rfl]
  exact GoodCone.Pentagon.all_faces

omit [Fintype ι] [DecidableEq ι] in
theorem hexagon (hz : z ∈ interior HexagonFan.fan.body) :
    Bounded HexagonToric.ray HexagonFan.fan z := by
  refine bounded _ _ _ GoodCone.Hexagon.dual_eq hz ?_
  rw [show HexagonFan.fan.next = HexagonToric.nextIndex by funext i; fin_cases i <;> rfl]
  exact GoodCone.Hexagon.all_faces

#print axioms adjacent
#print axioms independent
#print axioms full_rank
#print axioms hessian_action
#print axioms labels_continuous
#print axioms labels_pos
#print axioms bounded
#print axioms pentagon
#print axioms hexagon

end PolarVolumes.Residual
