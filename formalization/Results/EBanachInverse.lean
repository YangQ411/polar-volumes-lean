import Results.EBanachBoundary
import Results.EBanachFaces

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Filter Input Label Seeley
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1500000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
   (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
   (H : Target (body v z)) {f : Plane → Plane} {R : ι → Plane → ℝ}
   (hf : ∀ x ∈ body v z, ContDiffAt ℝ ∞ f x)
   (hd : ∀ x ∈ body v z, 0 < (fderiv ℝ f x).det)
   (hb : BijOn f (interior (body v z)) (interior (body v z)))
   (hr : ∀ i x, x ∈ body v z → ContDiffAt ℝ ∞ (R i) x)
   (he : ∀ i x, x ∈ body v z → ℓ v z (f x) i = ℓ v z x i * R i x)
   (hp : ∀ i x, x ∈ interior (body v z) → 0 < R i x)

include hv H hf hd hr he hp in
theorem boundary_factor_pos (hm : MapsTo f (body v z) (body v z)) (i : ι) (x : Plane)
    (hx : x ∈ body v z) : 0 < R i x := by
  have hne : (𝓝[interior (body v z)] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [interior_dense H]; exact hx)
  have hn : 0 ≤ R i x :=
    ge_of_tendsto ((hr i x hx).continuousAt.continuousWithinAt
      (s:=interior (body v z))) (eventually_nhdsWithin_of_forall fun y hy => (hp i y hy).le)
  apply hn.lt_of_ne
  intro h
  have hz : ℓ v z (f x) i = 0 := by rw [he i x hx,← h,mul_zero]
  have ha (j : ι) (hj : ℓ v z x j = 0) : ℓ v z (f x) j = 0 := by rw [he j x hx,hj,zero_mul]
  have h₀ := same_face hv hx hm (hf x hx) (hd x hx) ha i hz
  obtain ⟨D,hD⟩ := nonsingular (hf x hx) (hd x hx)
  have h₁ := (dl v F z hv i (f x)).comp x hD
  have h₂ := (dl v F z hv i x).mul ((hr i x hx).differentiableAt (by simp)).hasFDerivAt
  have hu := uniqueDiffOn_convex H.convex ⟨0,H.inside⟩ x hx
  have hs := (h₁.hasFDerivWithinAt.congr' (fun y hy => (he i y hy).symm) hx).fderivWithin hu
  have hzero : (cot (normal F z i)).comp (D : Plane →L[ℝ] Plane) = 0 := by
    have hh := hs.symm.trans (h₂.hasFDerivWithinAt.fderivWithin hu)
    simpa only [h₀,← h,zero_smul,add_zero] using hh
  have hc := DFunLike.congr_fun hzero (D.symm (f x))
  have hh : cot (normal F z i) (f x) = 0 := by simpa using hc
  have ha' : ℓ v z (f x) i = 1 + cot (normal F z i) (f x) := affine v F z hv i (f x)
  linarith

include hv H hf hd hb hr he hp in
theorem boundary_inverse :
    BijOn f (body v z) (body v z) ∧ (∀ i x, x ∈ body v z → 0 < R i x) ∧
    ∃ g : Plane → Plane, (∀ x ∈ body v z, ContDiffAt ℝ ∞ g x) ∧
      LeftInvOn g f (body v z) ∧ RightInvOn g f (body v z) := by
  have hs : ∀ x ∈ body v z, f x ∈ interior (body v z) → x ∈ interior (body v z) := by
    intro x hx hy
    by_contra h
    obtain ⟨i,hi⟩ := zero_label v F hv z x hx h
    have hp' := signs v F z hv hy i
    rw [he i x hx,hi,zero_mul] at hp'
    exact lt_irrefl _ hp'
  have hB := boundary_bijective H hb hs hf hd
  exact ⟨hB,boundary_factor_pos hv H hf hd hr he hp hB.mapsTo,
    inverse_smooth H.compact hf hd hB⟩

#check boundary_inverse
#print axioms boundary_inverse
end PolarVolumes.LocalLift
