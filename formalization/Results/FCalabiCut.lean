import Results.FCalabiBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

theorem fn_cont (r : Fn U) : ContinuousOn (fn r) U.dom :=
  fun _ h => (reg r h).continuousAt.continuousWithinAt

theorem ev_cont (r : Fn U) : Continuous (fun x : U.dom => ev x r) := by
  simp_rw [ev_fn]
  exact (fn_cont r).domRestrict

theorem cutoff (x : Z4) (hx : x ∈ U.dom) :
    ∃ (r : Fn U) (A : Set Z4), star r = r ∧
      IsCompact A ∧ A ⊆ U.dom ∧ A ∈ 𝓝 x ∧
      (∀ᶠ y in 𝓝 x, 1/2 < (fn r y).re) ∧
      (∀ y : U.dom, (ev y r).re ∈ Icc (0:ℝ) 1) ∧
      ∀ y ∈ A, fn r y ≠ 0 → A ∈ 𝓝 y := by
  obtain ⟨θ,hθ,hc,hs,hb,he⟩ := exists_contDiff_tsupport_subset
    (n:=⊤) (U.op.mem_nhds hx)
  let r : Fn U := lift (fun x => θ x) (fun z _ => Complex.ofRealCLM.contDiff.contDiffAt.comp z hs.contDiffAt)
  have h (y : U.dom) : ev y r = θ y := rfl
  have ht (y : Z4) (hy : y ∈ U.dom) : fn r y = θ y := (ev_fn ⟨y,hy⟩ r).symm.trans (h _)
  have hn (y : Z4) (hy : θ y ≠ 0) : tsupport θ ∈ 𝓝 y :=
    mem_of_superset ((isOpen_ne_fun hs.continuous continuous_const).mem_nhds hy)
      (subset_closure : Function.support θ ⊆ tsupport θ)
  refine ⟨r,tsupport θ,?_,hc,hθ,hn _ (by rw [he];norm_num),?_,?_,?_⟩
  · apply fn_ext
    intro y
    simp [ev_star,h]
  · have hl : (1:ℝ)/2 < (fn r x).re := by rw [ht x hx,he];norm_num
    exact ((Complex.continuous_re.continuousAt.comp (reg r hx).continuousAt).eventually (lt_mem_nhds hl))
  · intro y
    rw [h,Complex.ofReal_re]
    exact hb (mem_range_self _)
  · intro y hy hne
    apply hn
    rw [ht _ (hθ hy)] at hne
    exact_mod_cast hne

end PolarVolumes.LocalLift.Calabi
