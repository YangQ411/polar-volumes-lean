import Results.DualPotential

noncomputable section
namespace PolarVolumes.Transverse.Label
open Area GoodCone Set Filter Topology
open PentagonToric (Vec)
open scoped ContDiff

variable {ι : Type} [Fintype ι] (v : ι → Vec)

def ℓ (z y : Plane) (i : ι) := 3 * form (v i) (lift z y)

def entropy (z y : Plane) := ∑ i, ℓ v z y i * Real.log (ℓ v z y i)

variable (height : ∀ i, (v i).2.2 = 1)
include height

omit [Fintype ι] in
lemma radial (z y : Plane) (i : ι) (t : ℝ) :
    ℓ v z ((1-t) • y) i = t + (1-t)*ℓ v z y i := by
  simp [ℓ,form,lift,dot,height]
  ring

lemma along (z y : Plane) :
    ∃ n : ℝ, 0 ≤ n ∧ ((∃ i, ℓ v z y i = 0) → 0 < n) ∧
      DifferentiableAt ℝ (fun t : ℝ => entropy v z ((1-t) • y) - n * (t * Real.log t)) 0 := by
  let b : ι → ℝ := fun i => if ℓ v z y i = 0 then 1 else 0
  let f := fun i t => ℓ v z ((1-t) • y) i * Real.log (ℓ v z ((1-t) • y) i)
    - b i * (t * Real.log t)
  have hd (i : ι) : DifferentiableAt ℝ (f i) 0 := by
    by_cases h : ℓ v z y i = 0
    · simp [f,b,radial v height,h]
    · simp only [f,b,radial v height,if_neg h,zero_mul,sub_zero]
      have hp : DifferentiableAt ℝ (fun t : ℝ => t + (1-t) * ℓ v z y i) 0 := by fun_prop
      exact hp.mul (hp.log (by simpa using h))
  have hn (i : ι) : 0 ≤ b i := by unfold b; split <;> norm_num
  refine ⟨∑ i, b i,Finset.sum_nonneg (fun i _ => hn i),?_,?_⟩
  · rintro ⟨i,hi⟩
    exact Finset.sum_pos' (fun i _ => hn i) ⟨i,Finset.mem_univ i,by simp [b,hi]⟩
  · have he := DifferentiableAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
    simpa only [f,Finset.sum_sub_distrib,← Finset.sum_mul,entropy] using he

lemma slope (z : Plane) (h : Plane → ℝ) (y : Plane)
    (hz : ∃ i, ℓ v z y i = 0) (hd : DifferentiableAt ℝ h y) :
    Tendsto (fun t : ℝ => ((entropy v z ((1-t) • y) + h ((1-t) • y)) -
      (entropy v z y + h y)) / t) (𝓝[>] 0) atBot := by
  obtain ⟨n,_,hn,hg⟩ := along v height z y
  let g := fun t : ℝ => entropy v z ((1-t) • y) - n * (t * Real.log t) + h ((1-t) • y)
  have dh : DifferentiableAt ℝ (fun t : ℝ => h ((1-t) • y)) 0 := by
    have h' : DifferentiableAt ℝ h ((1-(0:ℝ)) • y) := by simpa using hd
    exact h'.comp 0 (show DifferentiableAt ℝ (fun t : ℝ => (1-t) • y) 0 by fun_prop)
  have dg : DifferentiableAt ℝ g 0 := hg.add dh
  have e := dg.hasDerivAt.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ ha => ne_of_gt ha))
  refine ((Real.tendsto_log_nhdsGT_zero.atBot_mul_const (hn hz)).atBot_add e).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ne_of_gt ht
  simp [g]
  field_simp
  ring

omit height in
theorem continuous (z : Plane) : Continuous (entropy v z) := by
  unfold entropy
  apply continuous_finsetSum
  intro i _
  exact Real.continuous_mul_log.comp (show Continuous (fun y => ℓ v z y i) by
    unfold ℓ form lift dot; fun_prop)

variable (F : Fan ι) (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
include hv
omit height in
theorem zero_label (z y : Plane) (hy : y ∈ body v z) (hn : y ∉ interior (body v z)) :
    ∃ i, ℓ v z y i = 0 := by
  rw [open_target F v hv z] at hn
  change ¬ ∀ i, 0 < form (v i) (lift z y) at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,by rw [ℓ,le_antisymm hi (hy i),mul_zero]⟩


/-- One smooth correction on the closed target. No whole-plane solution, gradient
range, growth, minimization or boundary derivative clause is assumed. -/
structure Correction (v : ι → Vec) (z : Plane) where
  h : Plane → ℝ
  g : Plane → Plane
  reg : ∀ y ∈ body v z, DifferentiableAt ℝ h y
  deriv : ∀ y ∈ interior (body v z),
    HasFDerivAt (fun x => entropy v z x + h x) (cot (g y)) y
  smooth : ∀ y ∈ interior (body v z), ContDiffAt ℝ ∞ g y
  pos : ∀ y ∈ interior (body v z), ∀ d : Plane, d ≠ 0 → 0 < dot (fderiv ℝ g y d) d
  det : ∀ y ∈ interior (body v z),
    (fderiv ℝ g y).det = Real.exp (dot (g y) y - (entropy v z y + h y))

variable [Nonempty ι]
def toDual (h₁ : ∀ i, (v i).2.2 = 1) (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
    (z : Plane) (hz : z ∈ interior F.body) (C : Correction v z) :
    Dual (body v z) where
  compact := compact F v hh z hz
  convex := convex F v hh z
  inside := zero_interior F v hh z
  u := fun x => entropy v z x + C.h x
  g := C.g
  cont := (continuous v z).continuousOn.add (fun y hy =>
    (C.reg y hy).continuousAt.continuousWithinAt)
  slope := fun y hy hn => slope v h₁ z C.h y (zero_label v F hh z y hy hn) (C.reg y hy)
  grad := C.deriv
  smooth := C.smooth
  positive := C.pos
  equation := C.det

#print axioms toDual
end PolarVolumes.Transverse.Label
