import Results.ChartCover
import Results.LiftedCover
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted
open PentagonToric (Vec)
open scoped ContDiff

set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 1000000

abbrev Z4 := Fin 2 → ℂ

def sectionPoint (T : Plane ≃ₗ[ℝ] Plane) (q₀ q : Plane) : Z4 :=
  fun i => (Real.sqrt (4 * corner T q₀ q i) : ℝ)

lemma section_cont (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) : Continuous (sectionPoint T q₀) := by
  have hc : Continuous (corner T q₀) :=
    T.continuous_of_finiteDimensional.comp (continuous_id.sub (continuous_const (y:=q₀)))
  exact continuous_pi fun i => Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_apply i).comp hc)).sqrt

lemma section_right (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) {q : Plane} (h : q ∈ sector T q₀) :
    liftPoint T q₀ (sectionPoint T q₀ q) = q := by
  have he : y (sectionPoint T q₀ q) = corner T q₀ q := by
    funext i
    have hn : 0 ≤ 4 * corner T q₀ q i := mul_nonneg (by norm_num) (h i)
    simp only [y,radius,sectionPoint,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hn]
    ring
  simp [liftPoint,he,corner,fromCorner]

lemma lift_onto_sector (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) :
    range (liftPoint T q₀) = sector T q₀ := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    rw [sector,mem_preimage,corner_lift]
    intro i
    unfold y radius
    positivity
  · intro h
    exact ⟨_,section_right T q₀ h⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}

structure LiftDomain (v : ι → Vec) (z : Plane) (s : Set Plane) where
  i : ι
  j : ι
  T : Plane ≃ₗ[ℝ] Plane
  q₀ : Plane
  D : Set Plane
  patch : Patch v z T q₀ i j D
  corner_in : MapsTo (corner T q₀) s D
  compact : IsCompact (closure (liftPoint T q₀ ⁻¹' s))
  valid : MapsTo y (closure (liftPoint T q₀ ⁻¹' s)) D

lemma domain_exists {s : Set Plane} (h : Covered v z s) : Nonempty (LiftDomain v z s) := by
  obtain ⟨i,j,T,q₀,D,hp,hm,hk,hy,_⟩ := h
  exact ⟨⟨i,j,T,q₀,D,hp,hm,hk,hy⟩⟩

lemma LiftDomain.image {s : Set Plane} (d : LiftDomain v z s) :
    liftPoint d.T d.q₀ '' (liftPoint d.T d.q₀ ⁻¹' s) = s ∩ body v z := by
  rw [image_preimage_eq_inter_range,lift_onto_sector,Patch.sector_eq v z d.patch s d.corner_in]

/-- Each chart uses the actual lift and has compact closure inside its patch.
    Its sites project exactly onto the closed polygon. -/
def RealizedCover (v : ι → Vec) (z : Plane) : Prop :=
  ∃ (J : Type) (_ : Finite J) (A : Cover J Z4 Plane),
    (∀ j, ∃ s : Set Plane, IsOpen s ∧ ∃ d : LiftDomain v z s,
      A.U j = liftPoint d.T d.q₀ ⁻¹' s ∧ A.proj j = liftPoint d.T d.q₀) ∧
    range A.point = body v z ∧
    ∀ α : ℝ, CompleteSpace (A.ZeroSpace α) ∧ CompleteSpace (A.TwoSpace α)

theorem FiniteAtlas.realized (H : FiniteAtlas v z) : RealizedCover v z := by
  classical
  obtain ⟨U,t,ht,hU⟩ := H
  let d (i : t) := Classical.choice (domain_exists (hU i.val i.property).2)
  let p (i : t) := liftPoint (d i).T (d i).q₀
  let V (i : t) := p i ⁻¹' U i.val
  have hi (i : t) : p i '' V i = U i.val ∩ body v z := (d i).image
  let J := {i : t // (V i).Nonempty}
  have ho (i : t) : IsOpen (V i) :=
    (hU i.val i.property).1.preimage (fromCorner_smooth.continuous.comp y_smooth.continuous)
  let A : Cover J Z4 Plane :=
    { U := fun j => V j.val
      op := fun j => ho j.val
      base := fun j => j.property.choose
      inside := fun j => j.property.choose_spec
      proj := fun j => p j.val }
  refine ⟨J,inferInstance,A,?_,?_,A.spaces_complete⟩
  · intro j
    exact ⟨U j.val.val,(hU j.val.val j.val.property).1,d j.val,rfl,rfl⟩
  · ext q
    constructor
    · rintro ⟨x,rfl⟩
      have h : A.point x ∈ p x.i.val '' V x.i.val := ⟨x.x,x.hx,rfl⟩
      rw [hi] at h
      exact h.2
    · intro hq
      obtain ⟨i,hi',hu⟩ := mem_iUnion₂.mp (ht hq)
      let k : t := ⟨i,hi'⟩
      have h : q ∈ p k '' V k := by rw [hi]; exact ⟨hu,hq⟩
      obtain ⟨x,hx,he⟩ := h
      exact ⟨⟨⟨k,⟨x,hx⟩⟩,x,hx⟩,he⟩

theorem pentagon_cover (h : z ∈ interior PentagonGeometry.fan.body) :
    RealizedCover PentagonToric.ray z :=
  (pentagon_atlas z h).realized

theorem hexagon_cover (h : z ∈ interior HexagonFan.fan.body) :
    RealizedCover HexagonToric.ray z :=
  (hexagon_atlas z h).realized

#print axioms lift_onto_sector
#print axioms FiniteAtlas.realized
#print axioms pentagon_cover
#print axioms hexagon_cover
end PolarVolumes.LocalLift