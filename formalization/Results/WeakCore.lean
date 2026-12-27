import Results.WeakRelative
import Results.WeakExclusionPerturbEndpoint
import Results.OperatorGraphPolynomialLabel
import Results.WeakExclusionDense

noncomputable section
namespace PolarVolumes.PolyCore
open Area MeasureTheory Filter Set Transverse Sublevel Gap Linearization Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)
variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1800000 in
/-- Dense shifted range from smooth polynomial clearing data. -/
theorem cleared_range (P : AtTime K φ φ₀ p p₀ t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] E) (hw : Continuous W)
    (hW : ∀ x (α : Plane →L[ℝ] ℝ), ‖W (p x) α‖^2 = Q φ x (fun i => α (Gap.e i)))
    {D : tests → L K ℝ} (hD : PullbackOperator K φ p D)
    {F H J₀ : Plane → Mat} {m δ : Plane → ℝ} (hF : ∀ x, F (p x) = hm φ x)
    (sF : Reg K F) (sJ : Reg K J₀) (hs : ∀ y ∈ interior K, ∀ i j, J₀ y i j = J₀ y j i)
    (sδ : ∀ y ∈ K, ContDiffAt ℝ ∞ δ y) (hδ : ∀ y ∈ K, 0 < δ y)
    (hh : ∀ i j, (fun y => H y i j) ∈ poly) (hm' : m ∈ poly)
    (hid : ∀ y ∈ interior K, H y = δ y • F y - m y • (J₀ y).adjugate ∧ m y = δ y * (F y).det) :
    DenseRange (fun u => massMap P.compact u - D (incl u)) := by
  obtain ⟨C,hC,hAc⟩ := bound_matrix P.compact sF
  have hcp : 0 < C := zero_lt_one.trans_le hC
  let η := 1/(100*C)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨d,σ,B,sσ,sB,sy,hd,hb,hc⟩ :=
    approximate_matrix P.compact sF sJ hs sδ hδ hh hm' hid he
  have hy (x) : p x ∈ interior K := P.image ▸ mem_range_self x
  have ha (x) := hAc _ (interior_subset (hy x))
  have hb' (x) := hb _ (hy x)
  have hc' (x) := hc _ (hy x)
  have hr := polynomial_range P hφ hp hF hd hC le_rfl ha hb' hc' sF sB sσ sy
  obtain ⟨M,_,point⟩ := perturb_endpoint P hφ hp h₀ hp₀ hF hd hC le_rfl ha hb' hc' sF sB sσ
  have err := relative_bound P hφ hp h₀ hp₀ W hw hW hD d point
  have ht := pullback_testGraph P hφ hp h₀ W hw hW hD
  exact polynomial_dense P.compact W hw ht d hr (by norm_num : (1:ℝ)/4 < 1) err

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

set_option maxHeartbeats 1800000 in
/-- Simultaneous polynomial approximation in the completed graph, mass and
operator norms for every fixed admissible path solution. -/
theorem labelled_core (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] E) (hw : Continuous W)
    {D : tests → L (body v z) ℝ} :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    AtTime (body v z) φ φ₀ U.q p₀ t →
    (∀ x (α : Plane →L[ℝ] ℝ), ‖W (U.q x) α‖^2 = Q φ x (fun i => α (Gap.e i))) →
    PullbackOperator (body v z) φ U.q D → PolynomialApproximation hk W hw D := by
  intro U P hW hD
  have hf := label_hm v F z height hv h k dh dk hd hk hφ P.grad
  have e := label_identities v F z hv h k dh dk hd
  have sr (y) (hy : y ∈ body v z) := inv_smooth v F z k (dk y hy) (hd y hy)
  have sj : Reg (body v z) (fun y => entries (fderiv ℝ k y)) :=
    fun y hy => entry_smooth ((dk y hy).fderiv_right (by simp))
  have hr := cleared_range P hφ hp h₀ hp₀ W hw hW hD hf
    (fun y hy => (sr y hy).2) sj (fun y hy => (e y hy).2.2) (fun y hy => (sr y hy).1)
    hd (head_poly v F z) (den_poly v z) (fun y hy => ⟨(e y hy).1,(e y hy).2.1⟩)
  exact polynomial_approximation hk W hw (pullback_testGraph P hφ hp h₀ W hw hW hD) hr

#print axioms cleared_range
#print axioms labelled_core
end PolarVolumes.PolyCore
