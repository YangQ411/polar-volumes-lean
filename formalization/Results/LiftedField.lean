import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FunProp

noncomputable section
namespace PolarVolumes.Lifted
open Set Filter BoundedContinuousFunction
open scoped Topology

variable {K F E : Type} [TopologicalSpace K]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supremum and weighted difference coordinates. A zero weight omits a pair. -/
abbrev Ambient (K F : Type) [TopologicalSpace K] [NormedAddCommGroup F] :=
  (K →ᵇ F) × (K × K →ᵇ F)

def graph (w : K → K → ℝ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (Ambient K F) where
  carrier := {u | ∀ x y, u.2 (x,y) = w x y • (u.1 x - u.1 y)}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro u v hu hv x y
    change u.2 (x,y) + v.2 (x,y) = w x y • ((u.1 x + v.1 x) - (u.1 y + v.1 y))
    rw [hu x y,hv x y,← smul_add,add_sub_add_comm]
  smul_mem' := by
    intro c u hu x y
    change c • u.2 (x,y) = w x y • (c • u.1 x - c • u.1 y)
    rw [hu x y, ← smul_sub, smul_comm]

variable {w : K → K → ℝ}

theorem graph_closed (w : K → K → ℝ) :
    IsClosed (graph w F : Set (Ambient K F)) := by
  change IsClosed {u : Ambient K F | ∀ x y, u.2 (x,y) = w x y • (u.1 x - u.1 y)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq ((evalCLM ℝ (x,y)).continuous.comp continuous_snd)
      ((((evalCLM ℝ x).continuous.comp continuous_fst).sub
        ((evalCLM ℝ y).continuous.comp continuous_fst)).const_smul _)

instance graphComplete [CompleteSpace F] : CompleteSpace (graph w F) :=
  (graph_closed w).completeSpace_coe

abbrev Field (w : K → K → ℝ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ↥(graph w F)

def atPoint (w : K → K → ℝ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : K) : Field w F →L[ℝ] F :=
  (evalCLM ℝ x).comp ((ContinuousLinearMap.fst ℝ _ _).comp (graph w F).subtypeL)

theorem point_bound (u : Field w F) (x : K) : ‖u.val.1 x‖ ≤ ‖u‖ :=
  (u.val.1.norm_coe_le_norm x).trans (norm_fst_le _)

theorem diff_bound (u : Field w F) (x y : K) :
    ‖w x y • (u.val.1 x - u.val.1 y)‖ ≤ ‖u‖ := by
  rw [← u.property x y]
  exact (u.val.2.norm_coe_le_norm _).trans (norm_snd_le _)

theorem field_ext (u v : Field w F) (h : ∀ x, u.val.1 x = v.val.1 x) : u = v := by
  apply Subtype.ext
  apply Prod.ext
  · exact BoundedContinuousFunction.ext h
  · apply BoundedContinuousFunction.ext
    rintro ⟨x,y⟩
    rw [u.property x y,v.property x y,h,h]

theorem field_le (u : Field w F) {M : ℝ} (hm : 0 ≤ M)
    (hv : ∀ x, ‖u.val.1 x‖ ≤ M)
    (hd : ∀ x y, ‖w x y • (u.val.1 x - u.val.1 y)‖ ≤ M) : ‖u‖ ≤ M := by
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ M
  apply max_le ((BoundedContinuousFunction.norm_le hm).mpr hv)
  apply (BoundedContinuousFunction.norm_le hm).mpr
  rintro ⟨x,y⟩
  rw [u.property x y]
  exact hd x y


/-- The discrete topology is used for the storage indices only.
All metric information is carried by the pair weights. -/
def pack [DiscreteTopology K] (w : K → K → ℝ) (f : K → F) (M : ℝ)
    (hv : ∀ x, ‖f x‖ ≤ M)
    (hd : ∀ x y, ‖w x y • (f x - f y)‖ ≤ M) : Field w F :=
  ⟨(ofNormedAddCommGroupDiscrete f M hv,
    ofNormedAddCommGroupDiscrete (fun p : K × K => w p.1 p.2 • (f p.1 - f p.2)) M
      (fun p => hd _ _)), fun _ _ => rfl⟩

theorem uniform_values {u : ℕ → Field w F} {v : Field w F} (h : Tendsto u atTop (𝓝 v))
    (s : Set E) (q : E → K) : TendstoUniformlyOn
      (fun n x => (u n).val.1 (q x)) (fun x => v.val.1 (q x)) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn x _
  rw [dist_comm, dist_eq_norm] at hn
  rw [dist_eq_norm]
  exact (point_bound (v - u n) (q x)).trans_lt hn

variable {Q : Type}

def compatible (w : K → K → ℝ) (p : K → Q) : Submodule ℝ (Field w ℝ) where
  carrier := {u | ∀ x y, p x = p y → u.val.1 x = u.val.1 y}
  zero_mem' := by intro x y _; rfl
  add_mem' := by
    intro u v hu hv x y h
    exact congrArg₂ (· + ·) (hu x y h) (hv x y h)
  smul_mem' := by
    intro c u hu x y h
    exact congrArg (c • ·) (hu x y h)

theorem compatible_closed (w : K → K → ℝ) (p : K → Q) :
    IsClosed (compatible w p : Set (Field w ℝ)) := by
  change IsClosed {u : Field w ℝ | ∀ x y, p x = p y → atPoint w ℝ x u = atPoint w ℝ y u}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (atPoint w ℝ x).continuous (atPoint w ℝ y).continuous

instance compatibleComplete {p : K → Q} : CompleteSpace (compatible w p) :=
  (compatible_closed w p).completeSpace_coe

#print axioms graph_closed
#print axioms compatible_closed
#print axioms uniform_values
end PolarVolumes.Lifted
