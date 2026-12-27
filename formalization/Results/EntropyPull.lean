import Results.GlobalTrace

noncomputable section
namespace PolarVolumes.TraceRef
open Finset Area Gap Matrix
open scoped ContDiff
variable {ι : Type} [Fintype ι] (B : Plane ≃L[ℝ] Plane) (N : Matrix ι I ℝ)

def dualRows : Matrix ι I ℝ := Matrix.of fun i => B.symm (N i)
def adj (x : Plane) : Plane := fun j => (B (e j)) ⬝ᵥ x

lemma decompose (x : Plane) : ∑ j, x j • e j = x := by
  ext k
  simp [e,Finset.sum_apply,Pi.single_apply]

lemma adj_spec (x v : Plane) : v ⬝ᵥ adj B x = (B v) ⬝ᵥ x := by
  conv_rhs => rw [← decompose v]
  rw [map_sum]
  simp [adj,dotProduct,Fin.sum_univ_two]
  ring

lemma adj_cancel (x : Plane) : adj B.symm (adj B x) = x := by
  ext i
  change B.symm (e i) ⬝ᵥ adj B x = _
  rw [adj_spec,B.apply_symm_apply]
  simp [dotProduct,e,Pi.single_apply]

omit [Fintype ι] in
lemma row_pull (x : Plane) : dualRows B N *ᵥ x = N *ᵥ adj B.symm x := by
  ext i
  exact (adj_spec B.symm x (N i)).symm

omit [Fintype ι] in
lemma row_range : Set.range N.mulVec ⊆ Set.range (dualRows B N).mulVec := by
  rintro y ⟨x,rfl⟩
  exact ⟨adj B x,by rw [row_pull,adj_cancel]⟩

omit [Fintype ι] in
lemma row_inj (hn : Function.Injective N.mulVec) : Function.Injective (dualRows B N).mulVec := by
  intro x y e
  rw [row_pull,row_pull] at e
  have eq := congrArg (adj B.symm.symm) (hn e)
  rwa [adj_cancel,adj_cancel] at eq

lemma diff_eval (f : Plane → ℝ) (x v : Plane) :
    ∑ j, v j * D j f x = fderiv ℝ f x v := by
  conv_rhs => rw [← decompose v]
  simp only [map_sum,map_smul,smul_eq_mul,D]

variable {N} {g : Plane → ℝ} {c : ι → ℝ}

omit [Fintype ι] in
theorem ell_pull (hg : ContDiff ℝ ∞ g) (x : Plane) :
    ell (dualRows B N) c (g ∘ B) x = ell N c g (B x) := by
  ext i
  unfold ell
  rw [diff_eval,diff_eval,fderiv_comp x (hg.differentiable (by simp) _) B.differentiable.differentiableAt]
  rw [(B.hasFDerivAt).fderiv]
  apply congrArg (fun t : ℝ => c i + t)
  change fderiv ℝ g (B x) (B (B.symm (N i))) = _
  rw [B.apply_symm_apply]

theorem Entropy.pull (h : Entropy N c g) : Entropy (dualRows B N) c (g ∘ B) := by
  refine ⟨h.smooth.comp B.contDiff,fun x i => ?_,fun x j => ?_⟩
  · rw [ell_pull B h.smooth]
    exact h.positive _ _
  rw [ell_pull B h.smooth]
  have m : ∑ i, (1 + Real.log (ell N c g (B x) i)) • N i = B x := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [mul_comm] using h.inverse (B x) j
  have a := congrArg (fun p => B.symm p j) m
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ContinuousLinearEquiv.symm_apply_apply] at a
  simpa only [dualRows,Matrix.of_apply,mul_comm] using a

#print axioms Entropy.pull
end PolarVolumes.TraceRef
