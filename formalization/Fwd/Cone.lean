import Fwd.FanFacets
import Results.PlusAtlasSmooth

noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open Reduction Diagram
open PentagonToric (Vec)
open scoped ContDiff Manifold
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 30000
set_option synthInstance.maxHeartbeats 400000

theorem selected (m : ℕ) :
    ∃ (s : Param m ℤ) (z : Area.Plane), Strict (point s) ∧ Witness (m+3) (hull (point s)) z ∧
      Admissible (point s) ∧ UnitCorner (point s) ∧
      point s (iC m) = (0,1) ∧ point s (iO m) = (0,0) ∧ point s (iX m) = (1,0) := by
  obtain ⟨s,z,h,w⟩ := select m
  exact ⟨s,z,h,w,(model h).1,(model h).2,anchors s⟩

variable {m : ℕ} {s : Param m ℤ}
def phaseLift (m : ℕ) (a : T) : Phase (Index m) := fun i =>
  (if i = iC m then a 1 else 0) + (if i = iO m then a 2 - a 0 - a 1 else 0) +
    (if i = iX m then a 0 else 0)

def sectionT (s : Param m ℤ) : Splitting (ray s) where
  lift := phaseLift m
  cont := by
    apply continuous_pi
    intro i
    unfold phaseLift
    split_ifs <;> fun_prop
  proj := by
    intro t
    funext i
    change (∑ k, rays (ray s) k i • phaseLift m t k) = t i
    simp only [phaseLift, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    fin_cases i <;> norm_num [rays,(anchored s).1,(anchored s).2.1,(anchored s).2.2]

theorem smoothLift (s : Param m ℤ) : Patch.SmoothS (sectionT s) := by
  intro E inst inst' x a h k
  change Patch.PD x (fun y => phaseLift m (a y) k)
  unfold phaseLift
  apply Patch.PD.add
  · apply Patch.PD.add
    · by_cases he : k = iC m
      · simp only [he,ite_true]; exact h 1
      · simp only [ite_eq_right he]; exact Patch.PD.const 0
    · by_cases he : k = iO m
      · simp only [he,ite_true]; exact ((h 2).sub (h 0)).sub (h 1)
      · simp only [ite_eq_right he]; exact Patch.PD.const 0
  · by_cases he : k = iX m
    · simp only [he,ite_true]; exact h 0
    · simp only [ite_eq_right he]; exact Patch.PD.const 0

theorem heightOne (s : Param m ℤ) (i : Index m) : (ray s i).2.2 = 1 := rfl

theorem kernelFree (hs : Strict (point s)) (x : shell (ray s)) (a : (β (ray s)).ker)
    (ha : a +ᵥ x = x) : a = 0 :=
  kernel_free (ray s) (σ m) (completion s) (good hs) (adjacentDet s) (fun i => Ne.symm (RoundTwo.Cyclic.rotate_ne m i)) x a ha

theorem latticeCone (hs : Strict (point s)) :
    LatticeCone (asFan hs) (ray s) (σ m) (sectionT s) := by
  refine ⟨fun i => ⟨rfl,rfl⟩,?_,(asFan hs).extreme,(asFan hs).inj,
    insideStrict hs,pointed _,section_one _,dual_exact _ _ (dualEq hs),
    ⟨iC m,iO m,iX m,anchoredBasis s⟩,supports hs,good hs,fun i => ⟨completion s i,adjacentDet s i⟩,
    moment_image _ (separates s),has_moment _,fun t => ⟨_,(sectionT s).proj t⟩,
    kernel_path _ (sectionT s),kernelFree hs,properties _ _ (heightOne s),
    ReebSlice.initial_mem _ (heightOne s) (separates s),projection_fibres _⟩
  intro i d _ _ h
  exact isUnit_of_dvd_one h

theorem rowDim (s : Param m ℤ) : Module.finrank ℝ (rowSpace (ray s)) = 3 := by
  unfold rowSpace
  rw [finrank_span_eq_card]
  · simp
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h₀ := congrFun hg (iC m)
    have h₁ := congrFun hg (iO m)
    have h₂ := congrFun hg (iX m)
    norm_num [Fin.sum_univ_succ,rays,(anchored s).1,(anchored s).2.1,(anchored s).2.2] at h₀ h₁ h₂
    fin_cases j <;> norm_num <;> linarith

def basisData (s : Param m ℤ) : Analytic.BasisData (ray s) :=
  ⟨iC m,iO m,iX m,unitDet s,by
    intro i j
    have e : (iC m ≠ i ∧ iC m ≠ j) ∨ (iO m ≠ i ∧ iO m ≠ j) ∨
        (iX m ≠ i ∧ iX m ≠ j) := by
      simp only [Ne,Fin.ext_iff,iC,iO,iX]
      omega
    rcases e with e | e | e
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩
    · exact ⟨_,e⟩,rowDim s⟩

/-- All m, including 0. The same cyclic index labels the extreme points
of the primal section and the irredundant facets of the dual. -/
theorem goodFan (hs : Strict (point s)) :
    LatticeCone (asFan hs) (ray s) (σ m) (sectionT s) ∧
    ((1,0) : Y) ∈ interior (GoodCone.dual (ray s)) ∧
    (∀ a ∈ GoodCone.dual (ray s), -a ∈ GoodCone.dual (ray s) → a = 0) ∧
    (∀ A, Facet (GoodCone.dual (ray s)) A ↔ ∃! i, A = wall s i) ∧
    (∀ i, ∃ a, GoodCone.form (ray s i) a < 0 ∧
      ∀ j, j ≠ i → 0 ≤ GoodCone.form (ray s j) a) ∧
    (∀ i, Function.Bijective (GoodCone.combine (ray s i) (ray s (σ m i)) (completion s i))) ∧
    (∀ v : Vec, GoodCone.combine (ray s (iC m)) (ray s (iO m)) (ray s (iX m)) (split v) = v) :=
  ⟨latticeCone hs,dualInterior s,dualPointed s,allFacets hs,irredundant hs,
    fun i => GoodCone.basis _ _ _ (adjacentDet s i),splitting s⟩

#check goodFan
#print axioms goodFan
#check selected
#print axioms selected
#check phaseLift
#print axioms phaseLift
#check sectionT
#print axioms sectionT
#check smoothLift
#print axioms smoothLift
#check heightOne
#print axioms heightOne
#check kernelFree
#print axioms kernelFree
#check latticeCone
#print axioms latticeCone
#check rowDim
#print axioms rowDim
#check basisData
#print axioms basisData
end Fwd

