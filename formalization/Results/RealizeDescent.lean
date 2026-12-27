import Results.RealizeEven
import Results.RealizeJet
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 800000

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover J Z4 Plane} {α : ℝ} {s : Set Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

include hv in
lemma LiftDomain.section_c2 (d : LiftDomain v z s) {q : Plane} (hq : q ∈ interior (body v z)) :
    ContDiffAt ℝ 2 (sectionPoint d.T d.q₀) q := by
  have hc : ContDiff ℝ 2 (corner d.T d.q₀) :=
    d.T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hp (i : Fin 2) : 0 < corner d.T d.q₀ q i := by
    fin_cases i
    · change 0 < corner d.T d.q₀ q 0
      rw [← (d.patch.matchLabels q).1]
      exact Residual.labels_pos v F z q hq hv _
    · change 0 < corner d.T d.q₀ q 1
      rw [← (d.patch.matchLabels q).2]
      exact Residual.labels_pos v F z q hq hv _
  apply contDiffAt_pi.mpr
  intro i
  have h : ContDiffAt ℝ 2 (fun a => (4:ℝ) * corner d.T d.q₀ a i) q :=
    (contDiff_const.mul (contDiff_pi.mp hc i)).contDiffAt
  exact (Complex.ofRealCLM.contDiff (n:=2)).contDiffAt.comp q (h.sqrt (mul_pos (by norm_num) (hp i)).ne')

lemma Genuine.domain (H : Genuine v z A) (u : A.TwoSpace α) (ha : 0 < α) {q : Plane}
    (hq : q ∈ body v z) :
    ∃ (s : Set Plane) (d : LiftDomain v z s), IsOpen s ∧ q ∈ s ∧
      ∀ x ∈ body v z ∩ s, ContDiffAt ℝ 2 (jetValue u ∘ liftPoint d.T d.q₀)
        (sectionPoint d.T d.q₀ x) := by
  obtain ⟨a,rfl⟩ := show q ∈ range A.point from H.2.symm ▸ hq
  obtain ⟨s,ho,d,hd,hp⟩ := H.1 a.i
  refine ⟨s,d,ho,?_,?_⟩
  · have h := a.hx
    rw [hd] at h
    rw [Cover.point,hp]
    exact h
  intro x hx
  have hm : x ∈ sector d.T d.q₀ :=
    (show x ∈ s ∩ sector d.T d.q₀ from by
      rw [Patch.sector_eq v z d.patch s d.corner_in]; exact ⟨hx.2,hx.1⟩).2
  have he : sectionPoint d.T d.q₀ x ∈ A.U a.i := by
    rw [hd,mem_preimage,section_right _ _ hm]
    exact hx.2
  rw [← hp]
  exact (lifted_c2 u a.i ha).contDiffAt ((A.op a.i).mem_nhds he)

include hv in
theorem Genuine.interior_c2 (H : Genuine v z A) (u : A.TwoSpace α) (ha : 0 < α)
    {q : Plane} (hq : q ∈ interior (body v z)) : ContDiffAt ℝ 2 (jetValue u) q := by
  obtain ⟨s,d,ho,hs,hd⟩ := H.domain u ha (interior_subset hq)
  refine ((hd q ⟨interior_subset hq,hs⟩).comp q (d.section_c2 hv hq)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hs,mem_interior_iff_mem_nhds.mp hq] with x hx hy
  have hm : x ∈ sector d.T d.q₀ :=
    (show x ∈ s ∩ sector d.T d.q₀ from by
      rw [Patch.sector_eq v z d.patch s d.corner_in]; exact ⟨hx,hy⟩).2
  simp only [Function.comp_apply,section_right _ _ hm]

abbrev Differential := Plane →L[ℝ] ℝ

def chartD (f : Plane → ℝ) (T : Plane ≃ₗ[ℝ] Plane) (q₀ q : Plane) : Differential :=
  (cot (fun i => 2 * fderiv ℝ (fderiv ℝ (f ∘ liftPoint T q₀))
      (sectionPoint T q₀ q) (imagDir i) (imagDir i))).comp T.toContinuousLinearEquiv.toContinuousLinearMap

lemma chartD_cont (f : Plane → ℝ) (T : Plane ≃ₗ[ℝ] Plane) (q₀ q : Plane)
    (h : ContDiffAt ℝ 2 (f ∘ liftPoint T q₀) (sectionPoint T q₀ q)) :
    ContinuousAt (chartD f T q₀) q := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ (f ∘ liftPoint T q₀)) (sectionPoint T q₀ q) :=
    h.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (f ∘ liftPoint T q₀))) (sectionPoint T q₀ q) :=
    h₁.fderiv_right (by norm_num)
  have hc := h₂.continuousAt.comp (section_cont T q₀).continuousAt
  have hcot : Continuous cot := by unfold cot; fun_prop
  apply ContinuousAt.clm_comp _ continuousAt_const
  apply hcot.continuousAt.comp
  exact continuousAt_pi.mpr fun i => continuousAt_const.mul
    ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const)

lemma chartD_eq (f : Plane → ℝ) (T : Plane ≃ₗ[ℝ] Plane) (q₀ q : Plane)
    (hq : q ∈ sector T q₀) (hf : ContDiffAt ℝ 2 f q) :
    chartD f T q₀ q = fderiv ℝ f q := by
  let w := sectionPoint T q₀ q
  let G := f ∘ fromCorner T q₀
  have he : fromCorner T q₀ (y w) = q := section_right _ _ hq
  have hd : ContDiffAt ℝ 2 G (y w) :=
    (show ContDiffAt ℝ 2 f (fromCorner T q₀ (y w)) by rw [he]; exact hf).comp _
      (fromCorner_smooth.of_le (by simp)).contDiffAt
  have hb : (fun i => 2 * fderiv ℝ (fderiv ℝ (f ∘ liftPoint T q₀)) w (imagDir i) (imagDir i)) =
      baseGrad G (y w) := by
    funext i
    exact (even_gradient G w i (by simp [w,sectionPoint]) hd).symm
  have hg : cot (baseGrad G (y w)) = fderiv ℝ G (y w) := by
    ext a
    rw [baseGrad_eq G]
    simp [cot_apply,dot,dotProduct,Fin.sum_univ_two]
  apply ContinuousLinearMap.ext
  intro a
  rw [chartD,hb,hg,ContinuousLinearMap.comp_apply]
  unfold G
  rw [fderiv_comp _ (by rw [he]; exact hf.differentiableAt (by simp)) (fromCorner_diff _ _ _).differentiableAt,
    ContinuousLinearMap.comp_apply,he,(fromCorner_diff _ _ _).fderiv]
  exact congrArg _ (T.symm_apply_apply a)

#print axioms Genuine.interior_c2
#print axioms chartD_eq
/-- Continuous closed-body derivative recovered by taking interior limits. -/
def interiorD (K : Set Plane) (f : Plane → ℝ) (x : Plane) :=
  limUnder (𝓝[interior K] x) (fderiv ℝ f)

lemma interiorD_local {K : Set Plane} {f : Plane → ℝ} {x : Plane}
    {V : Set Plane} (h : x ∈ closure (interior K)) (hv : IsOpen V) (hx : x ∈ V)
    (D : Plane → Differential) (hc : ContinuousAt D x)
    (he : ∀ q ∈ interior K ∩ V, D q = fderiv ℝ f q) :
    interiorD K f x = D x := by
  have : NeBot (𝓝[interior K] x) := mem_closure_iff_nhdsWithin_neBot.mp h
  apply Filter.Tendsto.limUnder_eq
  refine (hc.continuousWithinAt (s:=interior K)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hx)] with y hy hys
  exact he y ⟨hy,hys⟩

include hv in
theorem Genuine.derivative_extension (H : Genuine v z A) (T : Target (body v z))
    (u : A.TwoSpace α) (ha : 0 < α) :
    ContinuousOn (interiorD (body v z) (jetValue u)) (body v z) ∧
    ∀ x ∈ interior (body v z), HasFDerivAt (jetValue u) (interiorD (body v z) (jetValue u) x) x := by
  have hi (x) (hx : x ∈ body v z) : x ∈ closure (interior (body v z)) := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,T.inside⟩]
    exact subset_closure hx
  constructor
  · apply continuousOn_of_locally_continuousOn
    intro q hq
    obtain ⟨s,d,ho,hs,hd⟩ := H.domain u ha hq
    let D := chartD (jetValue u) d.T d.q₀
    have hc (x) (hx : x ∈ body v z ∩ s) : ContinuousAt D x :=
      chartD_cont _ _ _ _ (hd x hx)
    have he (x) (hx : x ∈ interior (body v z) ∩ s) : D x = fderiv ℝ (jetValue u) x := by
      have hm : x ∈ sector d.T d.q₀ :=
        (show x ∈ s ∩ sector d.T d.q₀ from by
          rw [Patch.sector_eq v z d.patch s d.corner_in]; exact ⟨hx.2,interior_subset hx.1⟩).2
      exact chartD_eq _ _ _ _ hm (H.interior_c2 hv u ha hx.1)
    refine ⟨s,ho,hs,(continuousOn_of_forall_continuousAt hc).congr ?_⟩
    exact fun x hx => interiorD_local (hi x hx.1) ho hx.2 D (hc x hx) he
  · intro x hx
    have hd := H.interior_c2 hv u ha hx
    have hc : ContinuousAt (fderiv ℝ (jetValue u)) x :=
      (hd.fderiv_right (m:=1) (by norm_num)).continuousAt
    rw [interiorD_local (hi x (interior_subset hx)) isOpen_univ (mem_univ x)
      (fderiv ℝ (jetValue u)) hc (fun _ _ => rfl)]
    exact (hd.differentiableAt (by simp)).hasFDerivAt

#print axioms Genuine.derivative_extension
end PolarVolumes.LocalLift