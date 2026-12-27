import Results.EBanachEven
import Results.RealizeDescent
import Results.SobolevMass
import Results.WeightExtension

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Filter Input Axis Lifted
open PentagonToric (Vec)
open scoped Topology ContDiff Matrix
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 9000

namespace Seeley

def embed (a : XY) : Z4 := ![(a.1:ℂ),(a.2:ℂ)]

theorem embed_smooth : ContDiff ℝ ∞ embed := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp contDiff_fst
  · exact Complex.ofRealCLM.contDiff.comp contDiff_snd

lemma embed_y (a b : ℝ) : y (embed (a,b)) = ![a^2/4,b^2/4] := by
  ext i
  fin_cases i <;> simp [embed,y,radius,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem local_descent {s : Set Plane} (ho : IsOpen s) {q : Plane} (hq : q ∈ s)
    (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ (f ∘ liftPoint T q₀) (liftPoint T q₀ ⁻¹' s)) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ x in 𝓝 q, x ∈ sector T q₀ → g x = f x := by
  obtain ⟨χ,hχ,_,ht,h1⟩ := cutoff ho hq
  let P := liftPoint T q₀
  have hP : ContDiff ℝ ∞ P := Sobolev.lift_smooth T q₀
  let F := fun w => χ (P w) * f (P w)
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : P w ∈ tsupport χ
    · exact (hχ.comp hP).contDiffAt.mul
        (hf.contDiffAt ((ho.preimage hP.continuous).mem_nhds (show w ∈ P ⁻¹' s from ht hw)))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hP.continuous.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hw)] with z hz
    have hh : P z ∉ Function.support χ := fun h => hz (subset_closure h)
    simp [F,Function.notMem_support.mp hh]
  have he : parity (F ∘ embed) := by
    constructor <;> intro a b <;> simp [F,P,liftPoint,embed_y]
  obtain ⟨G,hG,heq⟩ := smooth_even_descent (hF.comp embed_smooth) he
  have hc : ContDiff ℝ ∞ (corner T q₀) :=
    T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun x => G (corner T q₀ x 0,corner T q₀ x 1),
    hG.comp ((contDiff_pi.mp hc 0).prodMk (contDiff_pi.mp hc 1)),?_⟩
  filter_upwards [h1] with x hx
  intro hs
  let a := fun i => 2 * Real.sqrt (corner T q₀ x i)
  have ha (i) : a i ^ 2 / 4 = corner T q₀ x i := by
    unfold a
    rw [mul_pow,Real.sq_sqrt (hs i)]
    ring
  have hh : P (embed (a 0,a 1)) = x := by
    have hv : y (embed (a 0,a 1)) = corner T q₀ x := by
      rw [embed_y,ha,ha]
      ext i
      fin_cases i <;> rfl
    unfold P liftPoint
    rw [hv]
    simp [fromCorner,corner]
  have h := heq (a 0) (a 1)
  rw [ha,ha,Function.comp_apply] at h
  exact h.trans (by simp [F,hh,hx])

end Seeley

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
    {A : Cover J Z4 Plane}

/-- A smooth lifted field on every actual chart of a genuine cover has a
global smooth representative on the base, including all faces and corners. -/
theorem Genuine.smooth_extension (H : Genuine v z A) {f : Plane → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f ∘ A.proj i) (A.U i)) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f (body v z) := by
  apply Seeley.patch (Weight.closed_body v z)
  intro q hq
  obtain ⟨a,rfl⟩ := show q ∈ range A.point from H.2.symm ▸ hq
  obtain ⟨s,ho,d,hd,hp⟩ := H.1 a.i
  have hs : A.point a ∈ s := by
    have h := a.hx
    rw [hd] at h
    rw [Cover.point,hp]
    exact h
  have h := hf a.i
  rw [hd,hp] at h
  obtain ⟨g,hg,he⟩ := Seeley.local_descent ho hs d.T d.q₀ h
  refine ⟨g,hg.contDiffAt,?_,Eventually.of_forall fun _ => hg.contDiffAt⟩
  rw [Filter.EventuallyEq,eventually_nhdsWithin_iff]
  filter_upwards [ho.mem_nhds hs,he] with x hx hu
  intro hk
  exact hu (show x ∈ s ∩ sector d.T d.q₀ from by
    rw [Patch.sector_eq v z d.patch s d.corner_in]; exact ⟨hx,hk⟩).2

#print axioms Genuine.smooth_extension
end PolarVolumes.LocalLift
