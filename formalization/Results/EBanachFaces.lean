import Results.EBanachTube
import Results.RegularDual
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Area Transverse Set Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1350000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
   {f : Plane → Plane} (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

/-- The lineality space of the tangent cone of the body at x. -/
def directions (v : ι → Vec) (F : Fan ι) (z x : Plane) : Submodule ℝ Plane where
  carrier := {w | ∀ i, ℓ v z x i = 0 → cot (normal F z i) w = 0}
  zero_mem' := fun i _ => map_zero _
  add_mem' := fun {w u} hw hu i hi => by rw [map_add,hw i hi,hu i hi,add_zero]
  smul_mem' := fun a _ hw i hi => by rw [map_smul,hw i hi,smul_zero]

include hv in
theorem directions_line {x w : Plane} (hx : x ∈ body v z) (hw : w ∈ directions v F z x) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ body v z := by
  apply eventually_all.mpr
  intro i
  suffices ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ ℓ v z (x + t • w) i by
    filter_upwards [this] with t ht
    unfold ℓ at ht
    linarith
  rcases (show 0 ≤ ℓ v z x i from mul_nonneg (by norm_num) (hx i)).eq_or_lt with h|h
  · filter_upwards with t
    have ha (y : Plane) : ℓ v z y i = 1 + cot (normal F z i) y := affine v F z hv i y
    rw [ha,map_add,map_smul,hw i h.symm,smul_zero,add_zero,← ha,← h]
  · have hc : Continuous (fun t : ℝ => ℓ v z (x + t • w) i) := by
      unfold ℓ GoodCone.form lift dot
      fun_prop
    exact (hc.continuousAt (x:=0)).eventually (le_mem_nhds (by simpa using h))

include hv in
theorem directions_push {x : Plane} (hx : x ∈ body v z)
    (hm : MapsTo f (body v z) (body v z)) {D : Plane →L[ℝ] Plane} (hd : HasFDerivAt f D x)
    {w : Plane} (hw : w ∈ directions v F z x) : D w ∈ directions v F z (f x) := by
  intro i hi
  let p : ℝ → Plane := fun t => x + t • w
  have h0 : p 0 = x := by simp [p]
  have hp : HasDerivAt p w 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have hD : HasFDerivAt f D (p 0) := by rw [h0]; exact hd
  have h₁ := ((dl v F z hv i (f (p 0))).comp _ hD).comp_hasDerivAt 0 hp
  have h₂ : IsLocalMin (fun t => ℓ v z (f (p t)) i) 0 := by
    filter_upwards [directions_line hv hx hw] with t ht
    rw [h0,hi]
    exact mul_nonneg (by norm_num) (hm ht i)
  exact h₂.hasDerivAt_eq_zero h₁

/- No additional label can vanish. The differential maps the larger
lineality space into the smaller one and is injective. Consequently
the two spaces coincide and the chord from x to f x is tangent at f x. -/
include hv in
theorem same_face {x : Plane} (hx : x ∈ body v z)
    (hm : MapsTo f (body v z) (body v z)) (hf : ContDiffAt ℝ ∞ f x)
    (hd : 0 < (fderiv ℝ f x).det)
    (ha : ∀ i, ℓ v z x i = 0 → ℓ v z (f x) i = 0) :
    ∀ i, ℓ v z (f x) i = 0 → ℓ v z x i = 0 := by
  obtain ⟨D,hD⟩ := nonsingular hf hd
  let S := directions v F z (f x)
  have hsub : S ≤ directions v F z x := fun _ hw i hi => hw i (ha i hi)
  have hmap : ∀ w ∈ S, D.toLinearEquiv.toLinearMap w ∈ S :=
    fun _ hw => directions_push hv hx hm hD (hsub hw)
  let L : S →ₗ[ℝ] S := D.toLinearEquiv.toLinearMap.restrict hmap
  have hinj : Function.Injective L := by
    intro a b h
    exact Subtype.ext (D.injective (congrArg Subtype.val h))
  have ha' (i : ι) (y : Plane) : ℓ v z y i = 1 + cot (normal F z i) y := affine v F z hv i y
  have hw : f x - x ∈ directions v F z x := by
    intro i hi
    rw [map_sub]
    linarith [ha i hi,ha' i x,ha' i (f x)]
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective hinj
    ⟨D (f x-x),directions_push hv hx hm hD hw⟩
  have he : u.val = f x-x := D.injective (congrArg Subtype.val hu)
  have ht : f x - x ∈ S := he ▸ u.property
  intro i hi
  have h := ht i hi
  rw [map_sub] at h
  linarith [ha' i x,ha' i (f x)]

#print axioms same_face
end PolarVolumes.LocalLift.Seeley
