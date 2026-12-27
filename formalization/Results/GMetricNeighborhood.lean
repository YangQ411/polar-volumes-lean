import Results.FMetricMargin
import Results.GMetricData
import Results.GMetricReal
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)


/-- A fixed open exponential chart with constants independent of every member of
the second path above a fixed positive cutoff. The unknown w is any smooth representative of its increment. -/
theorem fixed_neighborhood_II (a : LiftDomain v z s) (hs : IsOpen s)
    (x : Z) (hx : x ∈ domain a.T a.q₀ s) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun t => U.ψ t - b
    ∀ T : PathData (body v z) φ₀ U.q, ∀ {δ : ℝ}, FixedMetricII height hv T δ →
    ∃ (V : Set Z) (g : Z → Z) (m C : ℝ),
      IsOpen V ∧ coordinate a F x ∈ V ∧ InverseJet (coordinate a F) x g ∧ 0 < m ∧ 0 < C ∧
      (∀ ζ ∈ V, g ζ ∈ domain a.T a.q₀ s ∧ coordinate a F (g ζ) = ζ ∧
        InverseJet (coordinate a F) (g ζ) g ∧ ContDiffAt ℝ ∞ g ζ ∧
        ContDiffAt ℝ ∞ (refPot a F b ∘ g) ζ ∧ ContDiffAt ℝ ∞ (refRicci a F b ∘ g) ζ ∧
        0 < determinant (complexHess (refPot a F b ∘ g) ζ)) ∧
      ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
        t ∈ Ico δ 1 → Primal (body v z) f p → Normalized f φ₀ U.q → Equation f φ₀ p U.q t c →
        Reconstructed height hv T.target f p →
        ∀ w : Plane → ℝ, ContDiff ℝ ∞ w → (∀ x, w (U.q x) = f x - φ₀ x) →
        ∀ ζ ∈ V, let H := complexHess ((refPot a F b + pull a w) ∘ g) ζ
          m ≤ H.a ∧ m ≤ determinant H ∧ blockTrace H ≤ C ∧
          Real.log (determinant H) = Real.log (determinant (complexHess (refPot a F b ∘ g) ζ)) +
            (refRicci a F b ∘ g) ζ - 3*t*pull a w (g ζ) + c ∧ |pull a w (g ζ)| ≤ C := by
  intro U φ₀ T δ₀ hm
  obtain ⟨M,D,B,K,hB,hK,_,he⟩ := hm
  obtain ⟨V,g,δ,d,hV,hxV,hg,hδ,hd',h⟩ := margin_frame height hv dh dk hd hk b a hs x hx
  let m := min ((1 / B) * δ) (Real.exp (-(2*D)) * δ)
  let C := max M (K*B*d)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < K * B * d) (le_max_right _ _)
  have hG (ζ : Z) (hζ : ζ ∈ V) :
      complexHess (refPot a F b ∘ g) ζ = basic a F 0 0 b (g ζ) := by
    obtain ⟨hw,hχ,hg',_⟩ := h ζ hζ
    have hs' : ContDiffAt ℝ 2 (refPot a F b) (g ζ) :=
      (base_smooth hv a _ _ dh dk b _ (a.valid (subset_closure hw))).of_le (by simp)
    have eq := actual_eq hg' hs'
    rw [hχ] at eq
    exact eq.symm
  refine ⟨V,g,m,C,hV,hxV,hg,by unfold m; positivity,hC,?_,?_⟩
  · intro ζ hζ
    obtain ⟨hw,hχ,hg',_,hd₀,_⟩ := h ζ hζ
    have hs' := hg'.smooth
    rw [hχ] at hs'
    have hx' := a.valid (subset_closure hw)
    refine ⟨hw,hχ,hg',hs',(base_smooth hv a _ _ dh dk b _ hx').comp ζ hs',
      (refRicci_smooth dh dk hd b a hx').comp ζ hs',?_⟩
    rw [hG ζ hζ]
    exact hδ.trans_le hd₀
  intro t c f p ht P hn hp hr w hw hew ζ hζ
  obtain ⟨hc,hE⟩ := he t c f p ht P hn hp hr
  have hf : ContDiff ℝ ∞ f := by
    obtain ⟨u,k,du,dk',hd₁,_,hq⟩ := hr
    exact TraceRef.smooth_primal (Weight.asBarrier v F z u k hv du dk' hd₁ height T.target.compact)
      (hq.symm ▸ P : Primal (body v z) f _)
  obtain ⟨hy,hχ,hg',ha₀,hd₀,htr⟩ := h ζ hζ
  have hs' : ContDiffAt ℝ ∞ (refPot a F b + pull a w) (g ζ) :=
    (base_smooth hv a _ _ dh dk b _ (a.valid (subset_closure hy))).add (pull_smooth a hw).contDiffAt
  have eq : chartBlock a F b w (g ζ) =
      complexHess ((refPot a F b + pull a w) ∘ g) ζ := by
    have ht' := actual_eq hg' (hs'.of_le (m:=2) (by simp))
    rw [hχ] at ht'
    exact ht'
  obtain ⟨ha,hdet,htrace,hle,hM⟩ := block_controls_II height hv dh dk hd hk b a hs
    t c f p P hp hf w hw hew M D B K hc hE (g ζ) (subset_closure hy)
  dsimp only
  rw [← eq,hG _ hζ]
  refine ⟨le_trans (min_le_left _ _) ((mul_le_mul_of_nonneg_left ha₀ (by positivity)).trans ha),
    le_trans (min_le_right _ _) ((mul_le_mul_of_nonneg_left hd₀ (Real.exp_pos _).le).trans hdet),
    htrace.trans ((mul_le_mul_of_nonneg_left htr (by positivity)).trans (le_max_right _ _)),
    ?_,hM.trans (le_max_left _ _)⟩
  rw [hle,Real.log_mul (Real.exp_pos _).ne' (hδ.trans_le hd₀).ne',Real.log_exp,Function.comp_apply]
  ring

#print axioms fixed_neighborhood_II
end Expo
end PolarVolumes.LocalLift
