import Sharp.Domain
import Sharp.Chain
import Sharp.FrameMap
import Sharp.FrameDual
import Sharp.Covariance
noncomputable section
namespace Sharp
open RoundTwo.Gen PolarVolumes.Area RoundTwo IntermediateField Set
variable {m : ℕ}

theorem twoStep (j : Index m) : σ m (σ m j) ≠ j := by
  intro e
  exact Cyclic.rotate_neighbors_ne m j ((σ m).symm_apply_eq.mpr e.symm)

theorem turnCast (p : Index m → V ℤ) (i j k : Index m) :
    Polygon.turn (castV ∘ p) i j k = ((turn p i j k : ℤ) : ℝ) := by
  simp [Polygon.turn,wedge,castV,turn,det]

theorem edges {p : Index m → V ℤ} (h : Strict p) :
    ∀ j, Polygon.Edge (castV ∘ p) j (σ m j) := by
  intro j
  refine ⟨Cyclic.rotate_ne m j,?_⟩
  intro k hk he
  rw [turnCast]
  exact_mod_cast h j k hk he

theorem distinct {p : Index m → V ℤ} (h : Strict p) : Function.Injective (castV ∘ p) := by
  intro i j he
  by_contra hne
  by_cases hh : j = σ m i
  · subst j
    have h0 := (edges h i).2 _ (twoStep i) (Cyclic.rotate_ne m _)
    unfold Polygon.turn at h0
    rw [← he,sub_self] at h0
    simp [wedge] at h0
  have h0 := (edges h i).2 j (Ne.symm hne) hh
  unfold Polygon.turn at h0
  rw [he,sub_self] at h0
  simp [wedge] at h0

def asFan {p : Index m → V ℤ} (h : Strict p) :=
  Polygon.fan (distinct h) (σ m) (edges h) (by simp [Index])

theorem insideStrict {p : Index m → V ℤ} (h : Strict p) :
    (interior (hull p)).Nonempty := by
  let F := asFan h
  let v := F.p
  refine ⟨(3:ℝ)⁻¹ • (v (iC m) + v (iO m) + v (iX m)), (F.interior_iff _).mpr ?_⟩
  intro i
  have hnn (j) : 0 ≤ F.slack i (v j) := sub_nonneg.mpr (F.support i j)
  have hgt (j) (hj : j ≠ i) (he : j ≠ σ m i) : 0 < F.slack i (v j) := by
    change 0 < dot (v i) (Polygon.outward (v i) (v (σ m i))) -
      dot (v j) (Polygon.outward (v i) (v (σ m i)))
    rw [Polygon.delta]
    exact (edges h i).2 j hj he
  have hh : 0 < F.slack i (v (iC m)) ∨ 0 < F.slack i (v (iO m)) ∨
      0 < F.slack i (v (iX m)) := by
    have e : (iC m ≠ i ∧ iC m ≠ σ m i) ∨ (iO m ≠ i ∧ iO m ≠ σ m i) ∨
        (iX m ≠ i ∧ iX m ≠ σ m i) := by
      simp only [Ne,Fin.ext_iff,iC,iO,iX]
      omega
    exact e.imp (fun h => hgt _ h.1 h.2) (Or.imp (fun h => hgt _ h.1 h.2) (fun h => hgt _ h.1 h.2))
  have eq : F.slack i ((3:ℝ)⁻¹ • (v (iC m) + v (iO m) + v (iX m))) =
      (F.slack i (v (iC m)) + F.slack i (v (iO m)) + F.slack i (v (iX m))) / 3 := by
    simp [Fan.slack,dot]
    ring
  rw [eq]
  rcases hh with h₁|h₁|h₁ <;> linarith [hnn (iC m), hnn (iO m), hnn (iX m)]

theorem model {s : Param m ℤ} (hs : Strict (point s)) :
    Admissible (point s) ∧ UnitCorner (point s) :=
  ⟨⟨distinct hs,insideStrict hs,(asFan hs).extreme.symm,edges hs,(B1 s).2,(corner s).1⟩,(corner s).2⟩

def asQ (s : Param m ℤ) : Param m ℚ := (Int.castRingHom ℚ) ∘ s
def mat (s : Param m ℤ) : Cov.Mat :=
  !![((get s (iO m)).1 : ℝ), ((get s (iX m)).1 : ℝ);
     ((get s (iO m)).2 : ℝ), ((get s (iX m)).2 : ℝ)]
def vec (s : Param m ℤ) := castV (get s (iC m))

theorem mat_det (s : Param m ℤ) :
    (mat s).det = ((det (get s (iO m)) (get s (iX m)) : ℤ) : ℝ) := by
  simp [mat,Matrix.det_fin_two,det,mul_comm]

theorem image_eq (s : Param m ℤ) :
    Cov.act (mat s) (vec s) '' hull (point s) = hull (moved s) := by
  unfold hull
  rw [Cov.hull, ← Set.range_comp]
  congr 2
  funext j
  apply plane_ext <;>
    simp [Cov.act, mat,vec,castV,Matrix.toLin'_apply,moved,act,mul_comm]

theorem zero_inside {s : Param m ℤ} (h : Strict (moved s)) (hh : ∀ i, 0 < height s i) :
    0 ∈ interior (hull (moved s)) := by
  apply ((asFan h).interior_iff _).mpr
  intro i
  change 0 < dot (castV (moved s i)) (Polygon.outward (castV (moved s i))
    (castV (moved s (σ m i)))) - dot 0 _
  have hp : 0 < ((height s i : ℤ) : ℝ) := by exact_mod_cast hh i
  simp [dot,castV,Polygon.outward]
  simp [height,det] at hp
  linarith
end Sharp
