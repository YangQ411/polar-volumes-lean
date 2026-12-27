import Results.RealizeJet
import Results.InteriorGlue
import Results.HolderJet
noncomputable section
namespace PolarVolumes.Lifted
open Set Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 950000

variable {I E Q V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Cover I E Q} {α M : ℝ}

/-- A bound on the full chart, with no comparison between different charts. -/
def OnCharts (A : Cover I E Q) (α M : ℝ) (f : I → E → V) : Prop :=
  (∀ i x, x ∈ A.U i → ‖f i x‖ ≤ M) ∧
  ∀ i x, x ∈ A.U i → ∀ y, y ∈ A.U i → ‖f i x - f i y‖ ≤ M * dist x y ^ α

theorem store_chart {f : I → E → V} (hm : 0 ≤ M) (hf : OnCharts A α M f) :
    ∃ b : Field (A.weight α) V, ‖b‖ ≤ M ∧ ∀ x : A.Site, b.val.1 x = f x.i x.x := by
  let g := fun x : A.Site => f x.i x.x
  have hb (x : A.Site) : ‖g x‖ ≤ M := hf.1 _ _ x.hx
  have hd (x y : A.Site) : ‖A.weight α x y • (g x - g y)‖ ≤ M := by
    rcases x with ⟨i,x,hx⟩
    rcases y with ⟨j,y,hy⟩
    by_cases h : i = j
    · subst j
      by_cases e : x = y
      · subst y; simpa [g] using hm
      have hp := Real.rpow_pos_of_pos (dist_pos.mpr e) α
      simpa only [Cover.weight,ite_true,g,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        inv_mul_eq_div] using (div_le_iff₀ hp).mpr (hf.2 i x hx y hy)
    simpa [Cover.weight,h] using hm
  exact ⟨pack _ g M hb hd,field_le _ hm hb hd,fun _ => rfl⟩

def inherited {X Y W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Submodule ℝ (X × Y × W)) : Norm S := inferInstance

instance chartNorm (B : Cover I E Q) (β : ℝ) : Norm (B.TwoSpace β) :=
  inherited (X:=B.ZeroSpace β) (Y:=Field (B.weight β) (Grad E)) (W:=Field (B.weight β) (Hess E))
    (jets (B.weight β) B.point B.U B.coord)

theorem assemble (f : I → E → ℝ) (hm : 0 ≤ M)
    (h0 : OnCharts A α M f)
    (h1 : OnCharts A α M (fun i => fderiv ℝ (f i)))
    (h2 : OnCharts A α M (fun i => fderiv ℝ (fderiv ℝ (f i))))
    (hd : ∀ i x, x ∈ A.U i → DifferentiableAt ℝ (f i) x ∧ DifferentiableAt ℝ (fderiv ℝ (f i)) x)
    (hc : ∀ x y : A.Site, A.point x = A.point y → f x.i x.x = f y.i y.x) :
    ∃ k : A.TwoSpace α, ‖k‖ ≤ M ∧ ∀ x : A.Site, k.val.1.val.val.1 x = f x.i x.x := by
  obtain ⟨a,ha,ea⟩ := store_chart hm h0
  obtain ⟨b,hb,eb⟩ := store_chart (V:=Grad E) hm h1
  obtain ⟨c,hc',ec⟩ := store_chart (V:=Hess E) hm h2
  have h : a ∈ compatible (A.weight α) A.point := by
    intro x y he
    rw [ea,ea,hc x y he]
  let v : Triple (A.weight α) A.point E := (⟨a,h⟩,b,c)
  have hv : v ∈ jets (A.weight α) A.point A.U A.coord := by
    intro i x hx
    have e0 : (fun z => a.val.1 (A.coord i z)) =ᶠ[𝓝 x] f i := by
      filter_upwards [(A.op i).mem_nhds hx] with z hz
      rw [A.coord_in _ _ hz,ea]
    have e1 : (fun z => b.val.1 (A.coord i z)) =ᶠ[𝓝 x] fderiv ℝ (f i) := by
      filter_upwards [(A.op i).mem_nhds hx] with z hz
      rw [A.coord_in _ _ hz,eb]
    constructor
    · change HasFDerivAt _ (b.val.1 (A.coord i x)) x
      rw [A.coord_in _ _ hx,eb]
      exact (hd i x hx).1.hasFDerivAt.congr_of_eventuallyEq e0
    · change HasFDerivAt _ (c.val.1 (A.coord i x)) x
      rw [A.coord_in _ _ hx,ec]
      exact (hd i x hx).2.hasFDerivAt.congr_of_eventuallyEq e1
  refine ⟨⟨v,hv⟩,?_,ea⟩
  exact max_le ha (max_le hb hc')

#print axioms assemble
end PolarVolumes.Lifted