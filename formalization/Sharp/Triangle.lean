import Sharp.Fans

/-! The anchored unit triangle in the order C,O,X, using the ordinary area
formula and strict minimum test as in RoundTwo.Triangle. -/
noncomputable section
namespace Sharp
open RoundTwo PolarVolumes.Area IntermediateField
namespace Tri

def vertex : Fin 3 → Plane := ![![0,1],![0,0],![1,0]]
def outward : Fin 3 → Plane := ![![-1,0],![0,-1],![1,1]]
def center : Plane := ![1/3,1/3]

theorem strict : Strict (point (0 : Param 0 ℤ)) := by
  unfold Strict
  decide

def fan : Fan (Fin 3) := asFan strict

theorem vertices : fan.p = vertex := by
  change castV ∘ point (0 : Param 0 ℤ) = vertex
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [castV,point,xx,uu,vertex]

theorem next : fan.next = ![1,2,0] := by
  funext i
  fin_cases i <;> rfl

theorem prev : fan.prev = ![2,0,1] := by
  funext i
  apply (finRotate 3).injective
  have h : finRotate 3 (fan.prev i) = i := fan.ends i
  rw [h]
  fin_cases i <;> rfl

theorem normals : fan.u = outward := by
  change (fun i => Polygon.outward (fan.p i) (fan.p (fan.next i))) = outward
  rw [vertices,next]
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [Polygon.outward,vertex,outward]

theorem inside : center ∈ interior fan.body := by
  rw [fan.interior_iff]
  intro i
  fin_cases i <;> norm_num [Fan.slack,vertices,normals,vertex,outward,center,dot]

theorem exact_area : fan.polarArea center = 27/2 := by
  rw [fan.area_formula center inside]
  norm_num [Fin.sum_univ_succ,Fan.slack,vertices,normals,prev,vertex,outward,center,dot,wedge]

theorem minimizes : IsMinOn fan.polarArea (interior fan.body) center := by
  have hs : ∀ v, ∑ i, fan.correction center v i = 0 := by
    intro v
    norm_num [Fin.sum_univ_succ,Fan.correction,PolarVolumes.PentagonExact.correction,
      Fan.num,Fan.slope,Fan.slack,vertices,normals,prev,next,vertex,outward,center,dot,wedge]
    ring
  intro w hw
  by_cases he : w = center
  · exact le_of_eq (congrArg fan.polarArea he.symm)
  exact (fan.strictMinimum center inside hs w hw he).le

theorem degree_one {v : ℝ} (hf : FiniteDimensional ℚ ℚ⟮v⟯)
    (hd : Module.finrank ℚ ℚ⟮v⟯ ≤ 1) : Module.finrank ℚ ℚ⟮v⟯ = 1 :=
  Nat.le_antisymm hd Module.finrank_pos
end Tri

theorem triangle :
    InClass 3 true (hull (point (0 : Param 0 ℤ))) ∧
    (∃! z, Cov.minAt (hull (point (0 : Param 0 ℤ))) z) ∧
    Cov.minAt (hull (point (0 : Param 0 ℤ))) ![1/3,1/3] ∧
    Minimum.area (hull (point (0 : Param 0 ℤ))) ![1/3,1/3] = 27/2 ∧
    IsAlgebraic ℚ (Minimum.area (hull (point (0 : Param 0 ℤ))) ![1/3,1/3]) ∧
    Module.finrank ℚ ℚ⟮Minimum.area (hull (point (0 : Param 0 ℤ))) ![1/3,1/3]⟯ = 1 := by
  obtain ⟨h,u⟩ := model Tri.strict
  let p := point (0 : Param 0 ℤ)
  have count : Nonempty (Fin 3 ≃ (hull p).extremePoints ℝ) := by
    unfold p
    rw [← h.extreme]
    exact ⟨Equiv.ofInjective _ h.inj⟩
  have int : ∀ x ∈ Set.range (castV ∘ p), ∀ i, ∃ a : ℤ, (a : ℝ) = x i := by
    rintro _ ⟨j,rfl⟩ i
    fin_cases i
    · exact ⟨(p j).1,rfl⟩
    exact ⟨(p j).2,rfl⟩
  obtain ⟨hu,bd⟩ := Bound.lattice (Set.finite_range _) int h.inside (by decide) count
  obtain ⟨_,_,ha,_,hfin,hd⟩ := bd Tri.center Tri.inside Tri.minimizes
  exact ⟨⟨p,rfl,h,fun _ => u⟩,hu,⟨Tri.inside,Tri.minimizes⟩,Tri.exact_area,ha,
    Tri.degree_one hfin hd⟩

#print axioms triangle
end Sharp
