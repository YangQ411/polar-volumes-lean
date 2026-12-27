import Results.PlusAtlasSmooth

/-! Affine toric realizations, including singularity at the unique excluded point. -/
noncomputable section
namespace PolarVolumes.Plus
open Reduction Diagram Toric
open PentagonToric (Vec)
open scoped ContDiff Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000

/-- These diagrams have first coordinates in [-1,1]. The height character is an
atom, and the characters (1,0,1), (-1,0,2) add to three times that atom. -/
theorem shifted_obstruction {ι : Type} (v : ι → Vec)
    (hp : ∀ a b : lattice v, a+b = 0 → a = 0 ∧ b = 0)
    (h : narrow v) (ht : ∀ i, (v i).2.2 = 1) (hb : ∀ i, -1 ≤ (v i).1 ∧ (v i).1 ≤ 1) :
    Obstruction (monomialApex hp).asIdeal := by
  let m : lattice v := ⟨(0,0,1),fun i => by simp [ev,ht]⟩
  let p : lattice v := ⟨(1,0,1),fun i => by simp [ev,ht]; linarith [(hb i).1]⟩
  let q : lattice v := ⟨(-1,0,2),fun i => by simp [ev,ht]; linarith [(hb i).2]⟩
  apply obstruction_of_atom m p q hp
  · intro a b he
    have ha (i : ι) : ev (v i) a.val ≤ 1 := by
      have e := congrArg (ev (v i)) (show a.val + b.val = m.val from congrArg Subtype.val he)
      rw [ev_add, show ev (v i) m.val = 1 by simp [ev,m,ht]] at e
      linarith [b.property i]
    rcases h a.val (fun i => ⟨a.property i,ha i⟩) with e | e
    · exact Or.inl (Subtype.ext e)
    · have he' : a = m := Subtype.ext e
      rw [he'] at he
      exact Or.inr (add_left_cancel (he.trans (add_zero m).symm))
  · exact fun e => (by decide : ((0,0,1) : Vec) ≠ 0) (congrArg Subtype.val e)
  · exact fun e => (by decide : ((1,0,1) : Vec) ≠ 0) (congrArg Subtype.val e)
  · exact fun e => (by decide : ((-1,0,2) : Vec) ≠ 0) (congrArg Subtype.val e)
  · exact fun e => (by decide : ((1,0,1) : Vec) ≠ (0,0,1)) (congrArg Subtype.val e)
  · exact fun e => (by decide : ((-1,0,2) : Vec) ≠ (0,0,1)) (congrArg Subtype.val e)
  · apply Subtype.ext
    change ((0,0,1) : Vec)+(0,0,1)+(0,0,1) = (1,0,1)+(-1,0,2)
    decide

namespace Quadratic

def apex : PrimeSpectrum (AddMonoidAlgebra ℂ (lattice ray)) :=
  monomialApex (lattice_positive _ _ _ _ full_basis_det)

theorem height_atom_bound : narrow ray := by
  rintro ⟨x,y,z⟩ h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [ev,ray] at h0 h1 h2 h3
  change (x,y,z) = (0,0,0) ∨ (x,y,z) = (0,0,1)
  simp only [Prod.mk.injEq]
  omega

theorem affineRealization : AffineRealization ray apex := by
  let fg := lattice_fg ray 0 1 3 full_basis_det
  let ft := AddMonoidAlgebra.finiteType_of_fg ℂ (lattice ray)
  have hc : StandardCover (ι := Fin 4) (lattice ray) :=
    Toric.cover _ _ _ adjacent_basis_det supports all_faces
  have he : (puncturedSpectrum (lattice ray))ᶜ = {apex} := apex_complement _
  have hs : Obstruction apex.asIdeal :=
    shifted_obstruction ray _ height_atom_bound height_one (by decide)
  have ha : AffineCone ray := ⟨smooth_of_cover hc,strict_lattice _ height_one⟩
  exact ⟨⟨fg,ft⟩,algebra_dimension hc,ha,he,locus _ he hs ha.1.2,
    Moment.finite_topology _ (fun _ hx => Moment.target_characters _ hx) fg,momentBridge⟩

theorem toricCone :
    LatticeCone fan ray nextIndex splitting ∧
    (∀ x : shell ray, Function.Surjective (fderiv ℝ (constraint ray) x.val) ∧
      LocalPresentation ray x.val ∧ Module.finrank ℝ (Tangent ray x.val) = 6) ∧
    SmoothCone ray ∧
    ContMDiff (𝓘(ℝ,Patch.R3).prod 𝓘(ℝ,Patch.Coord)) 𝓘(ℝ,Patch.Coord) ∞
      (Patch.action splitting) ∧
    AffineRealization ray apex :=
  ⟨latticeCone,shell_presentation ray nextIndex completion all_faces adjacent_basis_det row_dims,
    smoothCone,Patch.action_smooth splitting linkCovered smooth_lift,affineRealization⟩

#print axioms toricCone

end Quadratic

namespace Octic

def apex : PrimeSpectrum (AddMonoidAlgebra ℂ (lattice ray)) :=
  monomialApex (lattice_positive _ _ _ _ full_basis_det)

theorem height_atom_bound : narrow ray := by
  rintro ⟨x,y,z⟩ h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num [ev,ray] at h0 h1 h2 h3 h4
  change (x,y,z) = (0,0,0) ∨ (x,y,z) = (0,0,1)
  simp only [Prod.mk.injEq]
  omega

theorem affineRealization : AffineRealization ray apex := by
  let fg := lattice_fg ray 0 1 4 full_basis_det
  let ft := AddMonoidAlgebra.finiteType_of_fg ℂ (lattice ray)
  have hc : StandardCover (ι := Fin 5) (lattice ray) :=
    Toric.cover _ _ _ adjacent_basis_det supports all_faces
  have he : (puncturedSpectrum (lattice ray))ᶜ = {apex} := apex_complement _
  have hs : Obstruction apex.asIdeal :=
    shifted_obstruction ray _ height_atom_bound height_one (by decide)
  have ha : AffineCone ray := ⟨smooth_of_cover hc,strict_lattice _ height_one⟩
  exact ⟨⟨fg,ft⟩,algebra_dimension hc,ha,he,locus _ he hs ha.1.2,
    Moment.finite_topology _ (fun _ hx => Moment.target_characters _ hx) fg,momentBridge⟩

theorem toricCone :
    LatticeCone fan ray nextIndex splitting ∧
    (∀ x : shell ray, Function.Surjective (fderiv ℝ (constraint ray) x.val) ∧
      LocalPresentation ray x.val ∧ Module.finrank ℝ (Tangent ray x.val) = 7) ∧
    SmoothCone ray ∧
    ContMDiff (𝓘(ℝ,Patch.R3).prod 𝓘(ℝ,Patch.Coord)) 𝓘(ℝ,Patch.Coord) ∞
      (Patch.action splitting) ∧
    AffineRealization ray apex :=
  ⟨latticeCone,shell_presentation ray nextIndex completion all_faces adjacent_basis_det row_dims,
    smoothCone,Patch.action_smooth splitting linkCovered smooth_lift,affineRealization⟩

#print axioms toricCone

end Octic

end PolarVolumes.Plus
