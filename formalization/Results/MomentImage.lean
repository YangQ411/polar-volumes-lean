import Results.Representatives
import Results.Invariant
import Results.MomentBalance

noncomputable section
namespace PolarVolumes.Moment
open Toric Reduction AddMonoidAlgebra
open PentagonToric (Vec det)
open scoped Classical

variable {ι : Type} [Fintype ι] (v : ι → Vec)

/-- Coordinates of complex points of the affine toric cone away from its vertex. -/
def target : Set (lattice v → ℂ) :=
  {y | (∃ F : Point v, ∀ a, F (single a 1) = y a) ∧
    ∃ a : lattice v, a ≠ 0 ∧ y a ≠ 0}

omit [Fintype ι] in
theorem target_point {y : lattice v → ℂ} (hy : y ∈ target v)
    (h : ∀ a b : lattice v, a + b = 0 → a = 0 ∧ b = 0) :
    ∃ F : Point v, F ≠ apexEvaluation h ∧ ∀ a, F (single a 1) = y a := by
  obtain ⟨⟨F,hF⟩,a,ha,hne⟩ := hy
  refine ⟨F,fun he => hne ?_,hF⟩
  rw [← hF,he,apex_single,ite_eq_right ha]

/-- Balancing preserves the entire evaluation tuple and preserves each
nonzero coordinate. In particular the resulting point lies off the origin. -/
theorem balanced_rep (p : Patch v)
    (hc : ∀ k, k ≠ p.i → k ≠ p.j → 0 < p.C k)
    (hoff : ∃ k, k ≠ p.i ∧ k ≠ p.j)
    (x : ι → ℂ) (hx : ∀ k, k ≠ p.i → k ≠ p.j → x k ≠ 0)
    (F : Point v) (hF : Represents v F x)
    {y : lattice v → ℂ} (hy : ∀ a, F (single a 1) = y a) :
    ∃ z : coneShell v, mono v z.val = y := by
  obtain ⟨d,hd,hrow⟩ := Patch.moment_balance p hc x hx
  let z := fun k => (Real.exp (d k) : ℂ) * x k
  have hn : z ≠ 0 := by
    obtain ⟨k,hki,hkj⟩ := hoff
    intro he
    have hpos : (Real.exp (d k) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (d k)).ne'
    exact mul_ne_zero hpos (hx k hki hkj) (congrFun he k)
  refine ⟨⟨z,hrow,hn⟩,?_⟩
  change mono v z = y
  exact (mono_exp v x d hd).trans (funext fun a => (hF a).symm.trans (hy a))

theorem surjectiveP {y : lattice PentagonToric.ray → ℂ} (hy : y ∈ target PentagonToric.ray) :
    ∃ x : coneShell PentagonToric.ray, mono PentagonToric.ray x.val = y := by
  obtain ⟨F,hne,hF⟩ := target_point _ hy (lattice_positive _ _ _ _ PentagonToric.full_basis_det)
  obtain ⟨i,x,hx,hrep⟩ := representativeP F hne
  apply balanced_rep _ (Patch.Pentagon.canon i) _ _ x hx F hrep hF
  · intro k hki hkj
    change k ≠ i at hki
    change k ≠ PentagonToric.nextIndex i at hkj
    have h := PentagonToric.supports i k
    rw [ite_eq_right (not_or.mpr ⟨hki,hkj⟩)] at h
    change 0 < (det (PentagonToric.ray k) (PentagonToric.ray i)
      (PentagonToric.ray (PentagonToric.nextIndex i)) : ℝ)
    rw [cyclic_det]
    exact_mod_cast h
  · exact (show ∀ i : Fin 5, ∃ k, k ≠ i ∧ k ≠ PentagonToric.nextIndex i by decide) i

theorem surjectiveH {y : lattice HexagonToric.ray → ℂ} (hy : y ∈ target HexagonToric.ray) :
    ∃ x : coneShell HexagonToric.ray, mono HexagonToric.ray x.val = y := by
  obtain ⟨F,hne,hF⟩ := target_point _ hy (lattice_positive _ _ _ _ HexagonToric.full_basis_det)
  obtain ⟨i,x,hx,hrep⟩ := representativeH F hne
  apply balanced_rep _ (Patch.Hexagon.canon i) _ _ x hx F hrep hF
  · intro k hki hkj
    change k ≠ i at hki
    change k ≠ HexagonToric.nextIndex i at hkj
    have h := HexagonToric.supports i k
    rw [ite_eq_right (not_or.mpr ⟨hki,hkj⟩)] at h
    change 0 < (det (HexagonToric.ray k) (HexagonToric.ray i)
      (HexagonToric.ray (HexagonToric.nextIndex i)) : ℝ)
    rw [cyclic_det]
    exact_mod_cast h
  · exact (show ∀ i : Fin 6, ∃ k, k ≠ i ∧ k ≠ HexagonToric.nextIndex i by decide) i

end PolarVolumes.Moment
end
