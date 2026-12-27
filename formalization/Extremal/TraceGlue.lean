import Extremal.TraceBase
noncomputable section
namespace Extremal
open Set Filter Fwd.Warp 
open scoped ContDiff Topology
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 42000
set_option synthInstance.maxHeartbeats 550000
set_option maxRecDepth 2800
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ V] {C D : Conn V} {X Y : V → V} {p : V}

theorem div_smooth (hC : ContDiffAt ℝ ∞ C p) (hX : ContDiffAt ℝ ∞ X p) :
    ContDiffAt ℝ ∞ (div C X) p :=
  (tr (V:=V)).contDiff.contDiffAt.comp p (nab_smooth hC hX)

/-- Change all arguments at once, including the derivative of the transition and the
connection correction. -/
theorem div_transfer {F : V → V} (hF : ContDiffAt ℝ ∞ F p)
    (he : (fderiv ℝ F p).IsInvertible)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y (F p))
    (hc : ∀ u v, fderiv ℝ F p (C p u v) = fderiv ℝ (fderiv ℝ F) p u v +
      D (F p) (fderiv ℝ F p u) (fderiv ℝ F p v))
    (h : ∀ᶠ z in 𝓝 p, fderiv ℝ F z (X z) = Y (F z)) :
    div C X p = div D Y (F p) := by
  have heq (v : V) : fderiv ℝ F p (nab C X p v) = nab D Y (F p) (fderiv ℝ F p v) := by
    have d := (((hF.fderiv_right (m:=∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt.clm_apply hX.hasFDerivAt).unique
      ((hY.hasFDerivAt.comp p (hF.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq h)
    have a := congrArg (fun L : V →L[ℝ] V => L v) d
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply] at a
    have eq : fderiv ℝ (fderiv ℝ F) p (X p) v = fderiv ℝ (fderiv ℝ F) p v (X p) :=
      hF.isSymmSndFDerivAt (by simp) _ _
    simp only [nab,add_apply,map_add,hc,eq,← h.self_of_nhds,← a]
    abel
  obtain ⟨e,hf⟩ := he
  have u : e.toLinearEquiv.conj (nab C X p).toLinearMap = (nab D Y (F p)).toLinearMap := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    have h' := heq v
    rw [← hf] at h'
    simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
    change e (nab C X p (e.symm (e v))) = _
    rw [e.symm_apply_apply]
    exact h'
  unfold div
  rw [← u,LinearMap.trace_conj']

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

def weightAt (C : Conn V) (Y : U → V → V) (p : V)
    (d : ∀ u, DifferentiableAt ℝ (Y u) p) (add : ∀ u v, Y (u+v) = Y u + Y v)
    (scale : ∀ (r : ℝ) u, Y (r • u) = r • Y u) : U →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => (div C (Y u) p) / 2
    map_add' := by
      intro u v
      have h : nab C (Y (u+v)) p = nab C (Y u) p + nab C (Y v) p := by
        unfold nab
        rw [add,((d u).hasFDerivAt.add (d v).hasFDerivAt).fderiv,Pi.add_apply,map_add]
        abel
      change tr (nab C (Y (u + v)) p) / 2 = tr (nab C (Y u) p) / 2 + tr (nab C (Y v) p) / 2
      rw [h,map_add,add_div]
    map_smul' := by
      intro a u
      have h : nab C (Y (a • u)) p = a • nab C (Y u) p := by
        unfold nab
        rw [scale]
        erw [((d u).hasFDerivAt.const_smul a).fderiv]
        rw [Pi.smul_apply,map_smul,smul_add]
      change tr (nab C (Y (a • u)) p) / 2 = a * (tr (nab C (Y u) p) / 2)
      rw [h,map_smul,smul_eq_mul,mul_div_assoc]
  }
end Extremal
