import Results.HexagonToric
import Results.PentagonGeometry

namespace PolarVolumes.GoodCone
open PentagonToric (Vec det)

variable {ι : Type}

def form (p : Vec) (u : ℝ × Area.Plane) : ℝ :=
  u.1*p.2.2 + u.2 0*p.1 + u.2 1*p.2.1

def dual (v : ι → Vec) := {u : ℝ × Area.Plane | ∀ i, 0 ≤ form (v i) u}

def combine (p q r : Vec) (a : Vec) : Vec :=
  a.1 • p + a.2.1 • q + a.2.2 • r

def inverse (p q r x : Vec) : Vec := (det x q r,det p x r,det p q x)

theorem basis (p q r : Vec) (h : det p q r = 1) :
    Function.Bijective (combine p q r) := by
  have l (x : Vec) : inverse p q r (combine p q r x) = x := by
    have E : inverse p q r (combine p q r x) = det p q r • x := by
      apply Prod.ext
      · simp [inverse,combine,det]; ring
      · apply Prod.ext <;> simp [inverse,combine,det] <;> ring
    rw [E,h,one_smul]
  have r' (x : Vec) : combine p q r (inverse p q r x) = x := by
    have E : combine p q r (inverse p q r x) = det p q r • x := by
      apply Prod.ext
      · simp [inverse,combine,det]; ring
      · apply Prod.ext <;> simp [inverse,combine,det] <;> ring
    rw [E,h,one_smul]
  exact ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r'⟩

/-- The zero pairings at a nonzero point of the dual all belong to
a single consecutive pair that extends to an integral basis. -/
def good (v : ι → Vec) (next : ι → ι) : Prop :=
  ∀ u ∈ dual v, u ≠ 0 → ∃ i w, Function.Bijective (combine (v i) (v (next i)) w) ∧
    ∀ j, form (v j) u = 0 → j = i ∨ j = next i

theorem good_of_adjacent [Nonempty ι] (v : ι → Vec) (next : ι → ι) (c : ι → Vec)
    (hb : ∀ i, det (v i) (v (next i)) (c i) = 1)
    (ha : ∀ u ∈ dual v, u ≠ 0 → ∀ i j, form (v i) u = 0 → form (v j) u = 0 →
      i = j ∨ next i = j ∨ next j = i)
    (hne : ∀ i, next i ≠ i)
    (no3 : ∀ i j l, i ≠ j → j ≠ l → l ≠ i →
      next i = j → next l = i → next j ≠ l ∧ next l ≠ j) :
    good v next := by
  intro u hu hn
  by_cases h : ∃ i j, form (v i) u = 0 ∧ form (v j) u = 0 ∧ next i = j
  · obtain ⟨i,j,hi,hj,e⟩ := h
    refine ⟨i,c i,basis _ _ _ (hb _),?_⟩
    intro l hl
    by_cases il : l = i
    · exact Or.inl il
    by_cases jl : l = j
    · exact Or.inr (jl.trans e.symm)
    have li := ((ha u hu hn i l hi hl).resolve_left (Ne.symm il)).resolve_left
      (fun el => jl (el.symm.trans e))
    have ij : i ≠ j := fun h => hne i (e.trans h.symm)
    have n := no3 i j l ij (Ne.symm jl) il e li
    exact False.elim ((ha u hu hn j l hj hl).elim (Ne.symm jl) (fun h' => h'.elim n.1 n.2))
  · by_cases ex : ∃ i, form (v i) u = 0
    · obtain ⟨i,hi⟩ := ex
      refine ⟨i,c i,basis _ _ _ (hb _),?_⟩
      intro j hj
      rcases ha u hu hn i j hi hj with he|he|he
      · exact Or.inl he.symm
      · exact Or.inr he.symm
      · exact False.elim (h ⟨j,i,hj,hi,he⟩)
    · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      exact ⟨i,c i,basis _ _ _ (hb _),fun j hj => False.elim (ex ⟨j,hj⟩)⟩

namespace Pentagon
open PolarVolumes.PentagonToric

theorem dual_eq (u : ℝ × Area.Plane) (i : Fin 5) :
    form (ray i) u = u.1 + Area.dot (PentagonGeometry.fan.p i) u.2 := by
  fin_cases i <;> norm_num [form,ray,Area.dot,PentagonGeometry.fan,PentagonGeometry.vertex] <;> ring

set_option maxHeartbeats 1800000 in
theorem adjacency (u : ℝ × Area.Plane) (hu : u ∈ dual ray) (hn : u ≠ 0) :
    ∀ i j, form (ray i) u = 0 → form (ray j) u = 0 →
      i = j ∨ nextIndex i = j ∨ nextIndex j = i := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  norm_num [form,ray] at h0 h1 h2 h3 h4
  intro i j
  by_cases adj : i = j ∨ nextIndex i = j ∨ nextIndex j = i
  · exact fun _ _ => adj
  intro h k
  exfalso
  apply hn
  fin_cases i <;> fin_cases j <;> try exact False.elim (adj (by decide))
  all_goals norm_num [form,ray] at h k
  all_goals
    apply Prod.ext
    · change u.1 = 0
      linarith
    · apply Area.plane_ext
      · change u.2 0 = 0
        linarith
      · change u.2 1 = 0
        linarith

theorem all_faces : good ray nextIndex :=
  good_of_adjacent ray nextIndex completion adjacent_basis_det adjacency (by decide) (by decide)

theorem spans : Function.Bijective (combine (ray 0) (ray 1) (ray 2)) :=
  basis _ _ _ full_basis_det

end Pentagon

namespace Hexagon
open PolarVolumes.HexagonToric

theorem dual_eq (u : ℝ × Area.Plane) (i : Fin 6) :
    form (ray i) u = u.1 + Area.dot (HexagonFan.fan.p i) u.2 := by
  fin_cases i <;> norm_num [form,ray,Area.dot,HexagonFan.fan,HexagonFan.vertex] <;> ring

set_option maxHeartbeats 1800000 in
theorem adjacency (u : ℝ × Area.Plane) (hu : u ∈ dual ray) (hn : u ≠ 0) :
    ∀ i j, form (ray i) u = 0 → form (ray j) u = 0 →
      i = j ∨ nextIndex i = j ∨ nextIndex j = i := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  norm_num [form,ray] at h0 h1 h2 h3 h4 h5
  intro i j
  by_cases adj : i = j ∨ nextIndex i = j ∨ nextIndex j = i
  · exact fun _ _ => adj
  intro h k
  exfalso
  apply hn
  fin_cases i <;> fin_cases j <;> try exact False.elim (adj (by decide))
  all_goals norm_num [form,ray] at h k
  all_goals
    apply Prod.ext
    · change u.1 = 0
      linarith
    · apply Area.plane_ext
      · change u.2 0 = 0
        linarith
      · change u.2 1 = 0
        linarith

theorem all_faces : good ray nextIndex :=
  good_of_adjacent ray nextIndex completion adjacent_basis_det adjacency (by decide) (by decide)

theorem spans : Function.Bijective (combine (ray 0) (ray 1) (ray 2)) :=
  basis _ _ _ full_basis_det

end Hexagon

end PolarVolumes.GoodCone
