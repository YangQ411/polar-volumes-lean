import Results.ActualEntropy
import Results.TracePrimal
import Results.GlobalTrace

noncomputable section
namespace PolarVolumes.TraceRef
open Area Set Gap Transverse Transverse.Input
open scoped ContDiff
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- The solution gradient in dual coordinates differs from the reference
gradient by a term smooth up to every point of the compact body. -/
def Corrected (v : ι → Vec) (F : Fan ι) (z : Plane) (U : Barrier (body v z)) : Prop :=
  ∃ k : Plane → Plane, (∀ y ∈ body v z, ContDiffAt ℝ ∞ k y) ∧ U.g = Weight.grad v F z k

def PathInputs (v : ι → Vec) (F : Fan ι) (z : Plane) (g : Plane → ℝ) (q : Plane → Plane) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (U : Barrier (body v z)) (f : Plane → ℝ) (t c : ℝ),
    Corrected v F z U → Primal (body v z) f U.q → t ∈ Icc (0:ℝ) 1 →
    (First g U.q q t c ∨ Equation f g U.q q t c) → Gap.Trace.TraceInput f g C

def BothEstimates (v : ι → Vec) (F : Fan ι) (z : Plane) (g : Plane → ℝ)
    (q : Plane → Plane) : Prop :=
  (∃ B R : ℝ, 0 < B ∧ 0 < R ∧
    ∀ (t c : ℝ) (U : Barrier (body v z)) (f : Plane → ℝ),
    t ∈ Icc (0:ℝ) 1 → Corrected v F z U → Primal (body v z) f U.q →
    First g U.q q t c → Normalized f g q → Gap.Trace.Estimate f g B R) ∧
  ∀ s : ℝ, 0 < s → ∃ B R : ℝ, 0 < B ∧ 0 < R ∧
    ∀ (t c : ℝ) (U : Barrier (body v z)) (f : Plane → ℝ),
    t ∈ Ico s 1 → Corrected v F z U → Primal (body v z) f U.q →
    Equation f g U.q q t c → Normalized f g q → Gap.Trace.Estimate f g B R

variable (v : ι → Vec) (F : Fan ι) (z : Plane)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (hgood : GoodCone.good v F.next)

include hv hz hgood in
theorem path_inputs (V : Barrier (body v z)) (hw : V.g = Reference.g v F z)
    {g : Plane → ℝ} (B : Primal (body v z) g V.q) (ht : GlobalTrace v F z) :
    PathInputs v F z g V.q := by
  have hg := smooth_primal V B
  have eg := actual_entropy V hv hw B hg
  have match_labels (x : Plane) : ∃ y ∈ interior (body v z),
      ell (Residual.rows F z) (fun _ => 1/3) g x = Residual.labels v z y :=
    ⟨V.q x,V.mem x,actual_labels V hv B hg x⟩
  have hb := Residual.bounded v F z hv hz hgood
  have hl := Residual.log_lipschitz v F z hv V.q V.differentiable_q V.mem
    (fun s => by rw [← hw,V.right]) hz hb
  obtain ⟨C,hC,h⟩ := ht
  refine ⟨C,hC,?_⟩
  rintro U f t c ⟨k,dk,hu⟩ A hτ he
  have hf := smooth_primal U A
  refine ⟨Gap.Trace.fan_trace U V hv k dk hu hw A B hf hg hb hl,?_⟩
  have pf := Gap.Trace.primal_positive A hf
  have pg := Gap.Trace.primal_positive B hg
  rcases he with h₁|h₂
  · exact h f g _ t 0 (c+t*Real.log 9) eg match_labels hf pf pg hτ
      ⟨le_rfl,zero_le_one⟩ (first_log A B hf hg h₁)
  · exact h f g _ 1 t (c+Real.log 9) eg match_labels hf pf pg
      ⟨zero_le_one,le_rfl⟩ hτ (second_log A B hf hg h₂)

omit [Nonempty ι] [DecidableEq ι] in
theorem estimates {g : Plane → ℝ} (V : Barrier (body v z))
    (T : PathData (body v z) g V.q) (h : PathInputs v F z g V.q) :
    BothEstimates v F z g V.q := by
  have hg := smooth_primal V T.reference
  obtain ⟨C,hC,hi⟩ := h
  constructor
  · obtain ⟨M,D,_,hc⟩ := T.first
    refine ⟨Gap.Trace.bound C (2*M), Real.exp (2*D), by unfold Gap.Trace.bound; positivity,
      Real.exp_pos _,?_⟩
    intro t c U f ht hu A he hn
    exact Gap.Trace.controlled T.target A T.reference (smooth_primal U A) hg
      (hc t c f U.q ht A he hn) hC.le (hi U f t c hu A ht (.inl he))
  · intro s hs
    obtain ⟨M,D,hc⟩ := T.second s hs
    refine ⟨Gap.Trace.bound C (2*M), Real.exp (2*D), by unfold Gap.Trace.bound; positivity,
      Real.exp_pos _,?_⟩
    intro t c U f ht hu A he hn
    exact Gap.Trace.controlled T.target A T.reference (smooth_primal U A) hg
      (hc t c f U.q ht A he hn) hC.le
      (hi U f t c hu A ⟨hs.le.trans ht.1, ht.2.le⟩ (.inr he))

include hv hz hgood in
theorem both_estimates (height : ∀ i, (v i).2.2 = 1) (T : Target (body v z))
    (ht : GlobalTrace v F z) :
    let V := Reference.barrier v F z T height hv
    ∃ b : ℝ, let ψ := fun x => V.ψ x - b
             PathData (body v z) ψ V.q ∧ BothEstimates v F z ψ V.q := by
  intro V
  obtain ⟨_,hr⟩ := Reference.bounded v F z T height hv hz hgood
  obtain ⟨b,B,hm,hp⟩ := normalize T V.primal hr
  have H := path_data T B hp hm
  exact ⟨b,H,estimates v F z V H (path_inputs v F z hv hz hgood V rfl B ht)⟩

#print axioms path_inputs
#print axioms estimates
#print axioms both_estimates
end PolarVolumes.TraceRef