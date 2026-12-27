import Corner
import OrbitWeights
import TubeLink
import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization

open P3A P2B P4 P6 Set
open scoped Manifold ContDiff
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X]
  [IsManifold 𝓘(ℝ,V) ∞ X] [CompleteSpace V]
abbrev K2 := Circle × Circle
abbrev tmodel := (𝓡 1).prod (𝓡 1)
abbrev emb2 (s : T ≃* Tor) : K2 →* T :=
  s.symm.toMonoidHom.comp (MonoidHom.inr Circle K2)
def Smooth2 (X : Type*) [TopologicalSpace X] [MulAction T X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X] : Prop :=
  ∀ f : K2 →* T, Continuous f →
    ContMDiff (tmodel.prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ (fun z : K2 × X => f z.1 • z.2)

structure Good (p : X) (e : OpenPartialHomeomorph X V) : Prop where
  mem : p ∈ e.source
  zero : e p = 0
  fw : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e e.source
  bw : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm e.target
  der : HasMFDerivAt 𝓘(ℝ,V) 𝓘(ℝ,V) e p (ContinuousLinearMap.id ℝ V)

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 3000
theorem linearize (hs : Smooth2 X V) (A : Atlas T X V) (p : X)
    (hc : A.c p = chartAt V p)
    {S : Submodule ℝ (E 3)} (B : Splitting (MulAction.stabilizer T p) S) :
    ∃ e : OpenPartialHomeomorph X V, Good p e ∧
      ∀ h : K2, ∀ y ∈ e.source, emb2 (coordinates B) h • y ∈ e.source ∧
        e (emb2 (coordinates B) h • y) = jet A p (emb2 (coordinates B) h) (e y) := by
  let f := emb2 (coordinates B)
  letI : MulAction K2 X := MulAction.compHom X f
  have eq (h : K2) : f h = B.Q (1,fun i => if i = 0 then h.1 else h.2) := rfl
  have cont : Continuous f := by
    simp_rw [funext eq]
    exact B.Q.continuous.comp (continuous_const.prodMk (continuous_pi fun i => by
      by_cases hi : i = 0 <;> simp [hi] <;> fun_prop))
  letI : ContMDiffSMul tmodel 𝓘(ℝ,V) ∞ K2 X := ⟨hs f cont⟩
  have fix (h : K2) : h • p = p := by
    change f h ∈ MulAction.stabilizer T p
    rw [eq]
    exact (B.inStabilizer _ _).mpr rfl
  obtain ⟨σ,e,_,hp,h0,h1,h2,he,hσ,hd⟩ :=
    TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace
      (I := 𝓘(ℝ,V)) (n := ⊤) tmodel (by simp) fix
  refine ⟨e,⟨hp,h0,h1,h2,hd⟩,fun h y hy => ⟨(he h y hy).1,?_⟩⟩
  change e (h • y) = jet A p (f h) (e y)
  rw [(he h y hy).2,hσ]
  have hem : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (fun z : X => h • z) p :=
    (show ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun z : X => h • z) from
      (hs f cont).comp (contMDiff_const (c := h) |>.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  rw [hem.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    writtenInExtChartAt, fix, jet,hc]
  rfl

#print axioms linearize
#check TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace
#print axioms TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace
end P3
