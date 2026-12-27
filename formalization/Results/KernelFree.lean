import Results.ToricLink
import Results.GoodCone
import Mathlib.Tactic.Module

noncomputable section
namespace PolarVolumes.Reduction
open PentagonToric (Vec det)
open GoodCone
variable {ι : Type} (v : ι → Vec)

theorem row_coordinates (w : ι → ℝ) (hw : w ∈ rowSpace v) :
    ∃ u : ℝ × Area.Plane, ∀ i, w i = form (v i) u := by
  induction hw using Submodule.span_induction with
  | mem x h =>
    obtain ⟨k,rfl⟩ := h
    fin_cases k
    · exact ⟨(0,![1,0]), fun i => by simp [form,rays]⟩
    · exact ⟨(0,![0,1]), fun i => by simp [form,rays]⟩
    · exact ⟨(1,![0,0]), fun i => by simp [form,rays]⟩
  | zero => exact ⟨0, fun i => by simp [form]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨u',hu'⟩ := hy
    exact ⟨u+u', fun i => by simp [hu,hu',form]; ring⟩
  | smul a x _ hx =>
    obtain ⟨u,hu⟩ := hx
    exact ⟨a • u, fun i => by simp [hu,form]; ring⟩

variable [Fintype ι]
theorem shell_support (next : ι → ι) (hg : good v next) (x : shell v) :
    ∃ i, ∀ j, x.val j = 0 → j = i ∨ j = next i := by
  obtain ⟨u,hu⟩ := row_coordinates v (squared x.val) x.property.2
  have h : u ∈ dual v := fun j => by rw [← hu]; exact x.property.1.1 j
  have hn : u ≠ 0 := by
    intro he
    have hs := x.property.1.2
    simp [hu,he,form] at hs
  obtain ⟨i,_,_,hi⟩ := hg u h hn
  exact ⟨i, fun j hj => hi j (by rw [← hu]; simp [squared,hj])⟩

theorem pair_cancel {G : Type} [AddCommGroup G] (p q r : Vec) (hd : det p q r = 1)
    (a b : G) (h₁ : p.1 • a + q.1 • b = 0)
    (h₂ : p.2.1 • a + q.2.1 • b = 0) (h₃ : p.2.2 • a + q.2.2 • b = 0) :
    a = 0 ∧ b = 0 := by
  have f : det p q r • a =
      (q.2.1*r.2.2-q.2.2*r.2.1) • (p.1 • a + q.1 • b) -
      (q.1*r.2.2-q.2.2*r.1) • (p.2.1 • a + q.2.1 • b) +
      (q.1*r.2.1-q.2.1*r.1) • (p.2.2 • a + q.2.2 • b) := by unfold det; module
  have g : det p q r • b =
      (p.2.2*r.2.1-p.2.1*r.2.2) • (p.1 • a + q.1 • b) +
      (p.1*r.2.2-p.2.2*r.1) • (p.2.1 • a + q.2.1 • b) -
      (p.1*r.2.1-p.2.1*r.1) • (p.2.2 • a + q.2.2 • b) := by unfold det; module
  simp only [hd,one_smul,h₁,h₂,h₃,smul_zero,sub_zero,add_zero] at f g
  exact ⟨f,g⟩

theorem kernel_free (next : ι → ι) (c : ι → Vec) (hg : good v next)
    (hd : ∀ i, det (v i) (v (next i)) (c i) = 1) (hne : ∀ i, i ≠ next i)
    (x : shell v) (a : (β v).ker) (ha : a +ᵥ x = x) : a = 0 := by
  classical
  obtain ⟨i,hi⟩ := shell_support v next hg x
  have h (j : ι) (hj : j ∉ ({i,next i} : Finset ι)) : a.val j = 0 := by
    have hn : x.val j ≠ 0 := fun he => hj (by simpa using hi j he)
    exact rotate_cancel v (show rotate v a.val x = rotate v 0 x by rw [rotate_zero]; exact ha) j hn
  have hs (k : Fin 3) :
      rays v i k • a.val i + rays v (next i) k • a.val (next i) = 0 := by
    have e : ∑ j, rays v j k • a.val j = 0 :=
      congrFun (AddMonoidHom.mem_ker.mp a.property) k
    rw [← Finset.sum_subset (Finset.subset_univ ({i,next i} : Finset ι))
      (fun j _ hj => by rw [h j hj,smul_zero]), Finset.sum_pair (hne i)] at e
    exact e
  obtain ⟨h₁,h₂⟩ := pair_cancel _ _ _ (hd i) _ _ (hs 0) (hs 1) (hs 2)
  apply Subtype.ext
  funext j
  by_cases hj : j ∈ ({i,next i} : Finset ι)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h₁
    · exact h₂
  exact h j hj

open PentagonToric in
theorem pentagon_free (x : shell ray) (a : (β ray).ker) (ha : a +ᵥ x = x) : a = 0 :=
  kernel_free ray nextIndex completion GoodCone.Pentagon.all_faces adjacent_basis_det (by decide) x a ha

open HexagonToric in
theorem hexagon_free (x : shell ray) (a : (β ray).ker) (ha : a +ᵥ x = x) : a = 0 :=
  kernel_free ray nextIndex completion GoodCone.Hexagon.all_faces adjacent_basis_det (by decide) x a ha

end PolarVolumes.Reduction
