import Sharp.Maximum
import Results.GoodCone
import Results.FiniteGeneration

/-! Selected Phase I polygons and their height-one integral rays.
The cyclic order is C,O,X,... on the original (unmoved) array. -/
noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open PentagonToric (Vec)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32000

theorem select (m : ℕ) :
    ∃ s : Param m ℤ, ∃ z, Strict (point s) ∧ Witness (m+3) (hull (point s)) z := by
  by_cases h : m = 0
  · subst m
    exact ⟨0,_,Tri.strict,(attainment 3 le_rfl).2.1⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,s,_,hs,_,z,hw⟩ := minimizing m (by omega)
  exact ⟨s,z,hs.strict,hw.original⟩

variable {m : ℕ}
def ray (s : Param m ℤ) (i : Index m) : Vec :=
  ((point s i).1,(point s i).2,1)

theorem anchored (s : Param m ℤ) :
    ray s (iC m) = (0,1,1) ∧ ray s (iO m) = (0,0,1) ∧ ray s (iX m) = (1,0,1) := by
  simp [ray,(anchors s).1,(anchors s).2.1,(anchors s).2.2]

theorem unitDet (s : Param m ℤ) :
    PentagonToric.det (ray s (iC m)) (ray s (iO m)) (ray s (iX m)) = 1 := by
  rw [(anchored s).1,(anchored s).2.1,(anchored s).2.2]
  decide

theorem latticeFG (s : Param m ℤ) :
    AddMonoid.FG (Toric.lattice (ray s)) :=
  Toric.lattice_fg _ _ _ _ (unitDet s)

theorem anchoredBasis (s : Param m ℤ) :
    Function.Bijective (GoodCone.combine (ray s (iC m)) (ray s (iO m)) (ray s (iX m))) :=
  GoodCone.basis _ _ _ (unitDet s)

def split (v : Vec) : Vec := (v.2.1,v.2.2-v.1-v.2.1,v.1)

theorem splitting (s : Param m ℤ) (v : Vec) :
    GoodCone.combine (ray s (iC m)) (ray s (iO m)) (ray s (iX m)) (split v) = v := by
  rw [(anchored s).1,(anchored s).2.1,(anchored s).2.2]
  apply Prod.ext
  · simp [GoodCone.combine, split]
  · apply Prod.ext <;> simp [GoodCone.combine, split]

theorem complete (s : Param m ℤ) (i : Index m) :
    ∃ c : Vec, PentagonToric.det (ray s i) (ray s (σ m i)) c = 1 ∧ c.2.2 = 0 := by
  obtain ⟨a,b,e⟩ := (B1 s).2 i
  refine ⟨(-b,a,0),?_,rfl⟩
  simp only [PentagonToric.det,ray]
  linear_combination e

def completion (s : Param m ℤ) (i : Index m) := Classical.choose (complete s i)
theorem adjacentDet (s : Param m ℤ) (i : Index m) :
    PentagonToric.det (ray s i) (ray s (σ m i)) (completion s i) = 1 :=
  (Classical.choose_spec (complete s i)).1
theorem completionZero (s : Param m ℤ) (i : Index m) :
    (completion s i).2.2 = 0 := (Classical.choose_spec (complete s i)).2

theorem turns (s : Param m ℤ) (i j k : Index m) :
    PentagonToric.det (ray s i) (ray s j) (ray s k) = turn (point s) i j k := by
  simp [turn, Sharp.det, PentagonToric.det, ray]
  ring

theorem supports {s : Param m ℤ} (hs : Strict (point s)) (i j : Index m) :
    if j = i ∨ j = σ m i then PentagonToric.det (ray s i) (ray s (σ m i)) (ray s j) = 0
    else 0 < PentagonToric.det (ray s i) (ray s (σ m i)) (ray s j) := by
  rw [turns]
  split
  · next h => rcases h with rfl | rfl <;> simp [turn,Sharp.det]; ring
  · next h => exact hs i j (fun e => h (.inl e)) (fun e => h (.inr e))

theorem dualEq {s : Param m ℤ} (hs : Strict (point s)) (a : ℝ × Area.Plane) (i : Index m) :
    GoodCone.form (ray s i) a = a.1 + Area.dot ((asFan hs).p i) a.2 := by
  change GoodCone.form (ray s i) a = a.1 + Area.dot (castV (point s i)) a.2
  simp [GoodCone.form,ray,Area.dot,castV]
  ring

#check select
#print axioms select
#check ray
#print axioms ray
#check anchored
#print axioms anchored
#check unitDet
#print axioms unitDet
#check latticeFG
#print axioms latticeFG
#check anchoredBasis
#print axioms anchoredBasis
#check split
#print axioms split
#check splitting
#print axioms splitting
#check complete
#print axioms complete
#check completion
#print axioms completion
#check adjacentDet
#print axioms adjacentDet
#check completionZero
#print axioms completionZero
#check turns
#print axioms turns
#check supports
#print axioms supports
#check dualEq
#print axioms dualEq
end Fwd

