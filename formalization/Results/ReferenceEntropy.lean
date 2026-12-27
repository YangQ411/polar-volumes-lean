import Results.PathInput

noncomputable section
namespace PolarVolumes.Transverse.Input
open Area ConeHessian Set Filter Topology
open scoped ContDiff

/-! The inverse arguments below specialize the proof in Results.DualPotential
to strictly convex barriers before imposing any Monge–Ampère equation.
This permits using them for the path reference without assuming the endpoint. -/

structure Barrier (K : Set Plane) where
  compact : IsCompact K
  convex : Convex ℝ K
  inside : (0:Plane) ∈ interior K
  u : Plane → ℝ
  g : Plane → Plane
  cont : ContinuousOn u K
  slope : ∀ y ∈ K, y ∉ interior K →
    Tendsto (fun t : ℝ => (u ((1-t) • y) - u y)/t) (𝓝[>] 0) atBot
  grad : ∀ y ∈ interior K, HasFDerivAt u (cot (g y)) y
  smooth : ∀ y ∈ interior K, ContDiffAt ℝ ∞ g y
  positive : ∀ y ∈ interior K, ∀ d : Plane, d ≠ 0 → 0 < dot (fderiv ℝ g y d) d
 
namespace Barrier
variable {K : Set Plane} (U : Barrier K)

lemma reaches (x : Plane) : ∃ y ∈ interior K, U.g y = x ∧
    ∀ w ∈ K, U.u y - dot x y ≤ U.u w - dot x w := by
  let f := fun y => U.u y - dot x y
  have cf : ContinuousOn f K := U.cont.sub (by unfold dot; fun_prop)
  obtain ⟨y,hy,hm⟩ := U.compact.exists_isMinOn ⟨0,interior_subset U.inside⟩ cf
  have hi : y ∈ interior K := by
    by_contra hn
    have hd := (U.slope y hy hn).eventually (eventually_lt_atBot (-dot x y))
    obtain ⟨t,ht,ht0,ht1⟩ := (hd.and ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds))).exists
    have hk : (1-t) • y ∈ K := by
      simpa using U.convex hy (interior_subset U.inside) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have h : U.u y - dot x y ≤ U.u ((1-t) • y) - dot x ((1-t) • y) := hm hk
    rw [show dot x ((1-t) • y) = (1-t)*dot x y by simp [dot]; ring] at h
    linarith [(div_lt_iff₀ ht0).mp ht]
  have he (d : Plane) : dot (U.g y) d = dot x d := by
    have hc : Continuous (fun t : ℝ => y+t • d) := by fun_prop
    have hl : IsLocalMin (fun t : ℝ => f (y + t • d)) 0 := by
      filter_upwards [hc.continuousAt.eventually (isOpen_interior.eventually_mem
        (show y+(0:ℝ) • d ∈ interior K by simpa))] with t ht
      simpa using hm (interior_subset ht)
    have hd : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add y
    have h := ((U.grad y hi).sub (cot x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hd (by simp)
    exact sub_eq_zero.mp (hl.hasDerivAt_eq_zero h)
  refine ⟨y,hi,plane_ext ?_ ?_,fun _ hw => hm hw⟩
  · simpa [dot] using he ![1,0]
  · simpa [dot] using he ![0,1]

lemma inj : InjOn U.g (interior K) := by
  intro x hx y hy e
  by_contra hn
  let d := y-x
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  let f := fun t : ℝ => cot d (U.g (x+t • d))
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (cot d (fderiv ℝ U.g (x+t • d) d)) t := by
    have hi := U.convex.interior.add_smul_sub_mem hx hy ht
    have h := (U.smooth _ hi).differentiableAt (by simp)
    have h' : HasDerivAt (fun t : ℝ => x+t • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    exact (cot d).hasFDerivAt.comp_hasDerivAt t (h.hasFDerivAt.comp_hasDerivAt t h')
  have hs : StrictMonoOn f (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (ha t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(ha t (interior_subset ht)).deriv,cot_apply]
    have hp := U.positive _ (U.convex.interior.add_smul_sub_mem hx hy (interior_subset ht)) d hd
    simpa [d,dot,mul_comm] using hp
  have hlt := hs (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [f,d,e] at hlt

def q (x : Plane) := (U.reaches x).choose
theorem mem (x : Plane) : U.q x ∈ interior K := (U.reaches x).choose_spec.1
theorem right (x : Plane) : U.g (U.q x) = x := (U.reaches x).choose_spec.2.1
theorem left (y : Plane) (hy : y ∈ interior K) : U.q (U.g y) = y :=
  U.inj (U.mem _) hy (U.right _)

theorem image : range U.q = interior K := by
  exact Subset.antisymm (range_subset_iff.mpr U.mem) (fun y h => ⟨U.g y,U.left y h⟩)

theorem equivalence (x : Plane) :
    ∃ e : Plane ≃L[ℝ] Plane, e.toContinuousLinearMap = fderiv ℝ U.g (U.q x) := by
  let A := (fderiv ℝ U.g (U.q x)).toLinearMap
  have hin : Function.Injective A := by
    intro a b h
    by_contra hn
    have hp := U.positive _ (U.mem x) (a-b) (sub_ne_zero.mpr hn)
    change 0 < dot (A (a-b)) _ at hp
    simp [map_sub,h,dot] at hp
  have sur := (LinearMap.injective_iff_surjective (f := A)).mp hin
  exact ⟨(LinearEquiv.ofBijective A ⟨hin,sur⟩).toContinuousLinearEquiv,rfl⟩

theorem inverse_derivative (x : Plane) (e : Plane ≃L[ℝ] Plane)
    (he : e.toContinuousLinearMap = fderiv ℝ U.g (U.q x)) :
    HasFDerivAt U.q e.symm.toContinuousLinearMap x := by
  have h : HasStrictFDerivAt U.g e.toContinuousLinearMap (U.q x) := by
    rw [he]
    have hc := U.smooth _ (U.mem x)
    exact hc.hasStrictFDerivAt (hc.differentiableAt (by simp)).hasFDerivAt (by simp)
  have eq := h.localInverse_unique (g := U.q) (by
    filter_upwards [isOpen_interior.mem_nhds (U.mem x)] with y hy
    exact U.left y hy)
  have hi := h.to_localInverse.hasFDerivAt
  rw [U.right] at eq hi
  exact hi.congr_of_eventuallyEq eq


def ψ (x : Plane) := dot x (U.q x) - U.u (U.q x)

theorem differentiable_q : Differentiable ℝ U.q := by
  intro x
  obtain ⟨e,he⟩ := U.equivalence x
  exact (U.inverse_derivative x e he).differentiableAt

theorem differentiable : Differentiable ℝ U.ψ := by
  intro x
  have h := U.differentiable_q
  exact (show DifferentiableAt ℝ (fun x => dot x (U.q x)) x by unfold dot; fun_prop).sub
    ((U.grad _ (U.mem x)).differentiableAt.comp x (h x))

theorem growth : Growth K U.ψ := by
  obtain ⟨M,hM⟩ := U.compact.exists_bound_of_continuousOn U.cont
  constructor
  · refine ⟨M,fun x y hy => ?_⟩
    have hm : U.u (U.q x) - dot x (U.q x) ≤ U.u y - dot x y :=
      (U.reaches x).choose_spec.2.2 y hy
    have h := (abs_le.mp (show |U.u y| ≤ M from hM y hy)).2
    rw [ψ,show dot y x = dot x y by simp [dot,mul_comm]]
    linarith
  · refine ⟨M,fun x => ⟨U.q x,interior_subset (U.mem x),?_⟩⟩
    have h := (abs_le.mp (show |U.u (U.q x)| ≤ M from hM _ (interior_subset (U.mem x)))).1
    rw [ψ,show dot (U.q x) x = dot x (U.q x) by simp [dot,mul_comm]]
    linarith


theorem primal : Primal K U.ψ U.q := by
  refine ⟨?_,U.differentiable_q,?_,U.growth⟩
  · intro x
    have hf : fderiv ℝ U.ψ x = cot (U.q x) := by
      ext d
      have hd : HasDerivAt (fun t : ℝ => x+t • d) d 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
      have md := (U.differentiable_q x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
      have hv := (U.grad _ (U.mem x)).comp_hasDerivAt_of_eq 0 md (by simp)
      rw [U.right] at hv
      have hi (i : Fin 2) : HasDerivAt (fun t : ℝ => (x+t • d) i) (d i) 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (x i)
      have hp := (((hi 0).mul (hasDerivAt_pi.mp md 0)).add
        ((hi 1).mul (hasDerivAt_pi.mp md 1))).sub hv
      have he := (U.differentiable x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
      rw [he.unique hp]
      simp [cot_apply,dot]
      ring
    rw [← hf]
    exact (U.differentiable x).hasFDerivAt
  · intro x d hd
    obtain ⟨e,he⟩ := U.equivalence x
    have hn : e.symm d ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hd
    have hp := U.positive _ (U.mem x) _ hn
    rw [← he] at hp
    rw [(U.inverse_derivative x e he).fderiv]
    simpa [dot,mul_comm] using hp

theorem transform : Oscillation.Transform K U.u U.ψ := by
  intro x
  refine ⟨?_,U.q x,interior_subset (U.mem x),rfl⟩
  intro y hy
  have h : U.u (U.q x) - dot x (U.q x) ≤ U.u y - dot x y :=
    (U.reaches x).choose_spec.2.2 y hy
  unfold ψ
  linarith

end Barrier

namespace Reference
open Label GoodCone
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] (v : ι → Vec) (F : Fan ι) (z : Plane)

/-- Original path entropy uses labels 1/3 + (vᵢ−z)·y, while the compact
endpoint module uses labels multiplied by three. -/
def u (y : Plane) := ∑ i, form (v i) (lift z y) * Real.log (form (v i) (lift z y))
def offset (y : Plane) := ∑ i, (-Real.log 3) * ℓ v z y i
def offsetGrad : Plane := ∑ i, (-Real.log 3) • normal F z i
def g (y : Plane) := (1/3:ℝ) • G v F z (fun _ => offsetGrad F z) y

theorem exact_scale (y : Plane) :
    u v z y = (1/3:ℝ) * (entropy v z y + offset v z y) := by
  rw [u,entropy,offset,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold ℓ
  by_cases h : form (v i) (lift z y) = 0
  · simp [h]
  rw [Real.log_mul (by norm_num) h]
  ring

theorem cont : Continuous (u v z) := by
  unfold u
  exact continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp
    (show Continuous (fun y => form (v i) (lift z y)) by unfold form lift dot; fun_prop)

variable (hv : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)
include hv

lemma offset_grad (y : Plane) :
    HasFDerivAt (offset v z) (cot (offsetGrad F z)) y := by
  have hd (i : ι) := (dl v F z hv i y).const_mul (-Real.log 3)
  have e : cot (offsetGrad F z) = ∑ i, (-Real.log 3) • cot (normal F z i) := by
    change cotL _ = ∑ i, (-Real.log 3) • cotL (normal F z i)
    rw [offsetGrad,map_sum]
    simp only [map_smul]
  rw [e]
  exact HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)

theorem grad (y : Plane) (hy : y ∈ interior (body v z)) :
    HasFDerivAt (u v z) (cot (g v F z y)) y := by
  have hd := differentiate v F z hv (k := fun _ => offsetGrad F z) hy
    (offset_grad v F z hv y)
  have he : cot (g v F z y) = (1/3:ℝ) • cot (G v F z (fun _ => offsetGrad F z) y) :=
    map_smul cotL (1/3:ℝ) _
  rw [funext (exact_scale v z),he]
  exact hd.const_mul _

theorem smooth (y : Plane) (hy : y ∈ interior (body v z)) :
    ContDiffAt ℝ ∞ (g v F z) y :=
  (contDiffAt_const (c := (1/3:ℝ))).smul
    (smooth_G v F z hv hy (k := fun _ => offsetGrad F z) contDiffAt_const)

theorem slope (height : ∀ i, (v i).2.2 = 1)
    (y : Plane) (hy : y ∈ body v z) (hn : y ∉ interior (body v z)) :
    Tendsto (fun t : ℝ => (u v z ((1-t) • y) - u v z y)/t) (𝓝[>] 0) atBot := by
  have hs := Label.slope v height z (offset v z) y (zero_label v F hv z y hy hn)
    (offset_grad v F z hv y).differentiableAt
  refine tendsto_atBot.mpr ?_
  intro b
  filter_upwards [hs.eventually (eventually_le_atBot (3*b))] with t ht
  rw [exact_scale,exact_scale,← mul_sub,mul_div_assoc]
  linarith

theorem spans (hk : IsCompact (body v z)) (d : Plane) (hd : d ≠ 0) :
    ∃ i, dot (normal F z i) d ≠ 0 := by
  by_contra! hn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := fun x => x) continuous_id.continuousOn
  have mem (r : ℝ) : r • d ∈ body v z := by
    intro i
    have e := affine v F z hv i (r • d)
    rw [dot_smul,hn,mul_zero,add_zero,ℓ] at e
    linarith
  have h₀ : 0 ≤ B := (norm_nonneg _).trans (hB _ (mem 0))
  have h := hB _ (mem ((B+1)/‖d‖))
  have hp := norm_pos_iff.mpr hd
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne'] at h
  linarith

lemma matrix (y : Plane) (hy : y ∈ interior (body v z)) :
    fderiv ℝ (g v F z) y =
      (1/3:ℝ) • ∑ i, (ℓ v z y i)⁻¹ • outer (normal F z i) := by
  let k := fun _ : Plane => offsetGrad F z
  have hd := (smooth_G v F z hv hy (k := k) contDiffAt_const).differentiableAt (by simp)
  have h : fderiv ℝ (g v F z) y = (1/3:ℝ) • fderiv ℝ (G v F z k) y :=
    (hd.hasFDerivAt.const_smul (1/3:ℝ)).fderiv
  rw [h,dg v F z hv hy (k := k) contDiffAt_const]
  simp [k]

theorem positive (hk : IsCompact (body v z)) (y : Plane) (hy : y ∈ interior (body v z))
    (d : Plane) (hd : d ≠ 0) : 0 < dot (fderiv ℝ (g v F z) y d) d := by
  have e : dot (fderiv ℝ (g v F z) y d) d = (1/3:ℝ) *
      ∑ i, (ℓ v z y i)⁻¹ * (dot (normal F z i) d)^2 := by
    rw [matrix v F z hv y hy]
    rw [show ∀ b : Plane, dot b d = cotL b d from fun _ => rfl]
    rw [smul_apply,sum_apply,map_smul,map_sum,smul_apply,sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show ∀ b : Plane, cotL b d = dot b d from fun _ => rfl]
    simp [outer,cot_apply,dot]
    ring
  rw [e]
  obtain ⟨i,hi⟩ := spans v F z hv hk d hd
  have hp (j : ι) := signs v F z hv hy j
  exact mul_pos (by norm_num) (Finset.sum_pos' (fun j _ =>
    mul_nonneg (inv_pos.mpr (hp j)).le (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_pos (inv_pos.mpr (hp i)) (sq_pos_of_ne_zero hi)⟩)

def barrier (T : Target (body v z)) (height : ∀ i, (v i).2.2 = 1)
    (hh : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2) : Barrier (body v z) where
  compact := T.compact
  inside := T.inside
  convex := T.convex
  u := u v z
  g := g v F z
  cont := (cont v z).continuousOn
  slope := slope v F z hh height
  grad := grad v F z hh
  smooth := smooth v F z hh
  positive := positive v F z hh T.compact

def Ready (v : ι → Vec) (z : Plane) :=
  ∃ (f₀ : Plane → ℝ) (p₀ : Plane → Plane),
    Primal (body v z) f₀ p₀ ∧
    Oscillation.Transform (body v z) (u v z) f₀ ∧
    range p₀ = interior (body v z) ∧
    (∫ x, jacobian p₀ x) = MeasureTheory.volume.real (body v z) ∧
    ∀ s : ℝ, 0 < s →
      ∃ M : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
        t ∈ Ico s 1 → Primal (body v z) f p → Equation f f₀ p p₀ t c →
        Normalized f f₀ p₀ → ∀ x, |f x - f₀ x| ≤ M

theorem ready (T : Target (body v z)) (height : ∀ i, (v i).2.2 = 1) : Ready v z := by
  let U := barrier v F z T height hv
  exact ⟨U.ψ,U.q,U.primal,U.transform,U.image,(U.primal.mass T).2,
    fun _ hs => uniform T U.primal hs⟩

omit hv [Fintype ι] in
theorem pentagon :
    ∃ y, Comparison.Statement PentagonGeometry.fan y 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction y) ∧
      Ready PentagonToric.ray y := by
  obtain ⟨y,h,m,T,_⟩ := Input.pentagon
  exact ⟨y,h,m,ready _ _ y GoodCone.Pentagon.dual_eq T PentagonToric.height_one⟩

omit hv [Fintype ι] in
theorem hexagon :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      Ready HexagonToric.ray ![1,3*a] := by
  obtain ⟨a,ha,he,h,m,T,_⟩ := Input.hexagon
  exact ⟨a,ha,he,h,m,ready _ _ _ GoodCone.Hexagon.dual_eq T HexagonToric.height_one⟩

#print axioms Barrier.primal
#print axioms Barrier.transform
#print axioms exact_scale
#print axioms grad
#print axioms smooth
#print axioms slope
#print axioms spans
#print axioms positive
#print axioms ready
#print axioms pentagon
#print axioms hexagon
end Reference
end PolarVolumes.Transverse.Input

