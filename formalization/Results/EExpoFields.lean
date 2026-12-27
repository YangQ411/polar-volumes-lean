import Results.EExpoInverse
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

attribute [local instance high] RadialJet.gradGroup RadialJet.gradSpace RadialJet.hessGroup
  RadialJet.hessSpace RadialJet.topGroup RadialJet.topSpace

def coeff1 (f : Z → Z) (u v : Z) (x : Z) : Grad Z →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (K f u v x)

def coeff2 (f : Z → Z) (u v : Z) (x : Z) : Hess Z →L[ℝ] ℝ :=
  OpenPath.eval2 (J f x u) (J f x v)

theorem coeff1_smooth {f : Z → Z} {x : Z} (h : Regular f x) (u v : Z) :
    ContDiffAt ℝ ∞ (coeff1 f u v) x := by
  let U : Z →L[ℝ] Grad Z →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  exact U.contDiff.contDiffAt.comp x (K_smooth h u v)

theorem coeff2_smooth {f : Z → Z} {x : Z} (h : Regular f x) (u v : Z) :
    ContDiffAt ℝ ∞ (coeff2 f u v) x := by
  have e (a : Z) : ContDiffAt ℝ ∞ (fun y => J f y a) x :=
    (J_smooth h).clm_apply contDiffAt_const
  let U : Z →L[ℝ] Grad Z →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  let V : Z →L[ℝ] Hess Z →L[ℝ] Grad Z := ContinuousLinearMap.apply ℝ (Grad Z)
  exact (U.contDiff.contDiffAt.comp x (e v)).clm_comp (V.contDiff.contDiffAt.comp x (e u))

theorem entry_field [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (f : I → Z → Z) (hf : ∀ i x, x ∈ closure (A.U i) → Regular (f i) x) (u v : Z) :
    ∃ T : A.TwoSpace α →L[ℝ] X0 (A.weight α) id,
      ∀ (k : A.TwoSpace α) (x : A.Site) (g : Z → Z), InverseJet (f x.i) x.x g →
        val (T k) x = fderiv ℝ (fderiv ℝ ((jetValue k ∘ A.proj x.i) ∘ g)) (f x.i x.x) u v := by
  obtain ⟨a,ha'⟩ := H.smooth_field ha hl (fun i => coeff1 (f i) u v)
    (fun i x hx => (coeff1_smooth (hf i x hx) u v).of_le (by simp))
  obtain ⟨b,hb'⟩ := H.smooth_field ha hl (fun i => coeff2 (f i) u v)
    (fun i x hx => (coeff2_smooth (hf i x hx) u v).of_le (by simp))
  obtain ⟨T,hT⟩ := OpenPath.chart_operator A α a b
  refine ⟨T,?_⟩
  intro k x g hg
  obtain ⟨i,x,hx⟩ := x
  have hu := (lifted_c2 k i ha).contDiffAt ((A.op i).mem_nhds hx)
  obtain ⟨e₁,e₂⟩ := jets_at k i x hx
  rw [hT,ha',hb',← e₁,← e₂,hg.pullback hu]
  rfl

#print axioms entry_field
end Expo
end PolarVolumes.LocalLift
