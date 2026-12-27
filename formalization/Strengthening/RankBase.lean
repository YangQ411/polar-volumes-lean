import Toric.Frame
import Toric.Character
import Toric.Atoms
import Results.GeneralRank

/-! Coordinate transport for the height slice and both integral character encodings. -/
noncomputable section
namespace Strengthening
open P3A P2B Extremal Matrix Toric
open PolarVolumes.Area PolarVolumes.GeneralRank
open PolarVolumes.PentagonToric (Vec)
open scoped Matrix
set_option maxHeartbeats 1600000

def spanQ (b : E 3) := Submodule.span ℚ (Set.range b)

theorem entry_mem (b : E 3) (j : Fin 3) : b j ∈ spanQ b :=
  Submodule.subset_span (Set.mem_range_self j)

theorem span_transform (b : E 3) (Q : Mat ℚ) :
    spanQ (vecMul b (liftQ Q)) ≤ spanQ b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change (∑ i, b i * algebraMap ℚ ℝ (Q i j)) ∈ spanQ b
  apply Submodule.sum_mem
  intro i _
  rw [mul_comm, ← Algebra.smul_def]
  exact (spanQ b).smul_mem _ (entry_mem b i)

theorem span_basis (b : E 3) (Q R : Mat ℚ) (h : Q * R = 1) :
    spanQ (vecMul b (liftQ Q)) = spanQ b := by
  apply le_antisymm (span_transform b Q)
  have ht := span_transform (vecMul b (liftQ Q)) R
  have e : liftQ Q * liftQ R = 1 := by unfold liftQ; rw [← map_mul,h,map_one]
  rwa [vecMul_vecMul,e,vecMul_one] at ht

theorem slice_span {L : P6.Dual} (a : SliceFrame L) (b : E 3) (hb : L b = 3) :
    let z := (3:ℝ)⁻¹ • a.pt b
    spanQ b = spanQ ![1,z 0,z 1] ∧ rankQ b = rankQ ![1,z 0,z 1] := by
  let z := (3:ℝ)⁻¹ • a.pt b
  let t : E 3 := ![1,z 0,z 1]
  suffices e : spanQ b = spanQ t from ⟨e,congrArg (fun U : Submodule ℚ ℝ => Module.finrank ℚ U) e⟩
  apply le_antisymm
  · have eq : vecMul ![3*z 0,3*z 1,3] (liftQ a.Q) = b := a.reconstruct hb
    have h := span_transform ![3*z 0,3*z 1,3] a.Q
    rw [eq] at h
    refine h.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    have hm (j : Fin 3) : 3 * t j ∈ spanQ t := by
      simpa [Algebra.smul_def] using (spanQ t).smul_mem (3:ℚ) (entry_mem t j)
    fin_cases i
    · exact hm 1
    · exact hm 2
    · simpa [t] using hm 0
  · have h : spanQ (a.comp b) ≤ spanQ b := by
      rw [SliceFrame.comp,a.invQ]
      exact span_transform _ _
    have hm (j : Fin 3) : (3:ℝ)⁻¹ * a.comp b j ∈ spanQ b := by
      simpa [Algebra.smul_def] using (spanQ b).smul_mem ((3:ℚ)⁻¹) (h (entry_mem _ j))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · simpa [t,a.charge,hb] using hm 2
    · exact hm 0
    · exact hm 1

theorem full_independent {b : E 3} (hb : rankQ b = 3) : LinearIndependent ℚ b := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Fintype.card_fin]
  exact hb.symm

theorem weight_injective {b : E 3} (hb : rankQ b = 3) : Function.Injective (weight b) := by
  intro m n e
  have h : ∑ i, ((m i : ℚ) - (n i : ℚ)) • b i = 0 := by
    simp only [Algebra.smul_def,map_sub,map_intCast,sub_mul,Finset.sum_sub_distrib]
    simp only [weight,ivec,dotProduct] at e
    rw [show (∑ i, (m i:ℝ) * b i) = ∑ i, b i * (m i:ℝ) from
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _),e]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  funext i
  exact_mod_cast sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (full_independent hb) _ h i)

def toLattice (m : Vec) : Z 3 := ![m.1,m.2.1,m.2.2]

theorem toLattice_inj : Function.Injective toLattice := by
  intro u v e
  exact Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (congrFun e 2))

theorem weight_delta (z : Plane) (m : Vec) :
    weight (PolarVolumes.Comparison.direction z) (toLattice m) = delta z m := by
  simp [weight,delta,dotProduct,Fin.sum_univ_succ,toLattice,ivec]

theorem rank_three_weights {b : E 3} (hb : rankQ b = 3) :
    Function.Injective (weight b) ∧
    (∀ C : Set P6.Dual, Set.InjOn (weight b) {m | regular C m}) ∧
    (∀ z : Plane, b = PolarVolumes.Comparison.direction z →
      Function.Injective (delta z) ∧
      ∀ (k : ℕ) (s : Sharp.Param k ℤ), Set.InjOn (delta z) {m | atom s m}) := by
  refine ⟨weight_injective hb, fun _ => (weight_injective hb).injOn, ?_⟩
  rintro z rfl
  have h : Function.Injective (delta z) := by
    intro m n he
    apply toLattice_inj
    apply weight_injective hb
    rwa [weight_delta,weight_delta]
  exact ⟨h,fun _ _ => h.injOn⟩

/-- The cone cut out by the original rows, with zero included. -/
def characterCone {ι : Type} (p : ι → Vec) : Set P6.Dual :=
  {w | ∀ i, 0 ≤ w (ivec (toLattice (p i)))}

theorem integral_evaluation (p m : Vec) :
    dual (ivec (toLattice m)) (ivec (toLattice p)) = (PolarVolumes.Toric.ev p m : ℝ) := by
  change ivec (toLattice p) ⬝ᵥ ivec (toLattice m) = _
  simp [toLattice,ivec,dotProduct,Fin.sum_univ_succ,PolarVolumes.Toric.ev]
  ring

theorem regular_iff_lattice {ι : Type} (p : ι → Vec) (m : Vec) :
    regular (characterCone p) (toLattice m) ↔ m ∈ PolarVolumes.Toric.lattice p := by
  change (∀ i, 0 ≤ dual (ivec (toLattice m)) (ivec (toLattice (p i)))) ↔
    (∀ i, 0 ≤ PolarVolumes.Toric.ev (p i) m)
  simp only [integral_evaluation]
  apply forall_congr'
  intro i
  norm_cast

end Strengthening
