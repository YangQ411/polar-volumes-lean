import Sharp.Base
noncomputable section
namespace Sharp
open RoundTwo.Gen PolarVolumes.Area RoundTwo IntermediateField Set

def castV (v : V ℤ) : Plane := ![(v.1 : ℝ),(v.2 : ℝ)]
def hull {n : ℕ} (p : Fin n → V ℤ) : Set Plane := convexHull ℝ (range (castV ∘ p))
def Full {n : ℕ} (p : Fin n → V ℤ) : Prop :=
  Submodule.span ℤ (range (fun ij : Fin n × Fin n => p ij.1 - p ij.2)) = ⊤
def UnitCorner {n : ℕ} (p : Fin n → V ℤ) : Prop :=
  ∃ j, |det (p (finRotate n j) - p j)
    (p (finRotate n (finRotate n j)) - p (finRotate n j))| = 1

/-- A cyclic enumeration witnesses conditions on the actual extreme set of the hull. -/
structure Admissible {n : ℕ} (p : Fin n → V ℤ) : Prop where
  inj : Function.Injective (castV ∘ p)
  inside : (interior (hull p)).Nonempty
  extreme : range (castV ∘ p) = (hull p).extremePoints ℝ
  edge : ∀ j, Polygon.Edge (castV ∘ p) j (finRotate n j)
  primitive : ∀ j, IsCoprime ((p (finRotate n j)).1 - (p j).1) ((p (finRotate n j)).2 - (p j).2)
  span : Full p

def InClass (n : ℕ) (unit : Bool) (P : Set Plane) : Prop :=
  ∃ p : Fin n → V ℤ, P = hull p ∧ Admissible p ∧ (unit = true → UnitCorner p)

def degrees (n : ℕ) (unit : Bool) : Set ℕ :=
  {d | ∃ P, InClass n unit P ∧ ∃ z ∈ interior P, IsMinOn (Minimum.area P) (interior P) z ∧
    Module.finrank ℚ ℚ⟮Minimum.area P z⟯ = d}

variable {m : ℕ}
theorem anchors (s : Param m ℤ) :
    point s (iC m) = (0,1) ∧ point s (iO m) = (0,0) ∧ point s (iX m) = (1,0) := by
  simp [point,xx,uu,iC,iO,iX]

theorem anchor_span {p : Index m → V ℤ} (hc : p (iC m) = (0,1))
    (ho : p (iO m) = (0,0)) (hx : p (iX m) = (1,0)) : Full p ∧ UnitCorner p := by
  constructor
  · let L := Submodule.span ℤ (range (fun ij : Index m × Index m => p ij.1 - p ij.2))
    have he (j : Index m) : p j ∈ L := by
      apply Submodule.subset_span
      exact ⟨(j,iO m),by simp [ho]⟩
    apply top_unique
    intro v _
    have heq : v = v.1 • p (iX m) + v.2 • p (iC m) := by
      rw [hx,hc]
      ext <;> simp
    change v ∈ L
    rw [heq]
    exact L.add_mem (L.smul_mem _ (he _)) (L.smul_mem _ (he _))
  · refine ⟨iC m,?_⟩
    have h₁ : finRotate (m+3) (iC m) = iO m := by
      apply Fin.ext
      rw [coe_finRotate]
      simp [iC,iO,Fin.ext_iff]
    have h₂ : finRotate (m+3) (iO m) = iX m := by
      apply Fin.ext
      rw [coe_finRotate]
      simp [iO,iX,Fin.ext_iff]
    rw [h₁,h₂,hc,ho,hx]
    norm_num [det]

theorem corner {m : ℕ} (s : Param m ℤ) : Full (point s) ∧ UnitCorner (point s) :=
  anchor_span (anchors s).1 (anchors s).2.1 (anchors s).2.2

theorem subset_lattice (n : ℕ) (u : Bool) :
    degrees n u ⊆ RoundTwoPlus.latticeDegrees n := by
  rintro d ⟨P,⟨p,rfl,hp,_⟩,z,hz,hm,hd⟩
  refine ⟨range (castV ∘ p), finite_range _,?_,hp.inside,?_,z,hz,hm,hd⟩
  · rintro _ ⟨j,rfl⟩ i
    fin_cases i
    · exact ⟨(p j).1,rfl⟩
    · exact ⟨(p j).2,rfl⟩
  · change Nonempty (Fin n ≃ (hull p).extremePoints ℝ)
    rw [← hp.extreme]
    exact ⟨Equiv.ofInjective _ hp.inj⟩

theorem inclusion (n : ℕ) : degrees n true ⊆ degrees n false := by
  rintro d ⟨P,⟨p,h,g,_⟩,hz⟩
  exact ⟨P,⟨p,h,g,by simp⟩,hz⟩
end Sharp
