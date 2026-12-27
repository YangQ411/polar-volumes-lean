import QLevel

noncomputable section
namespace P2Q
open PolarVolumes PolarVolumes.Analytic PolarVolumes.Plus.Quadratic
open LinkIntegral Dynamics ConeHessian Set Moment Comparison
open Reduction.Patch (Coord)
open scoped ContDiff Real Matrix Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32000
set_option synthInstance.maxHeartbeats 800000

-- The fixed compact group Reduction.T is (ℝ/ℤ)^3. Its Lie parameter is in radians.
variable {M : Type} [TopologicalSpace M] {J : Type}
    (D : J → OpenPartialHomeomorph M Coord)
    (g : J → Field) (ξ : J → Domain → Domain) (η : J → Form)
    (a : C(Reduction.T,C(M,M)))

def inChart (i j : J) (t : Reduction.T) (x : Domain) :=
  modelEquiv (D j (a t ((D i).symm (modelEquiv.symm x))))

def ChartTorus (b : Space) : Prop :=
  Function.Injective a ∧
  (∀ t s p, a (t+s) p = a t (a s p)) ∧ (∀ p, a 0 p = p) ∧
  Function.Surjective radians ∧
  (∀ s, (∀ p, a (radians s) p = p) ↔ ∀ i, ∃ k : ℤ, s i = 2*π*k) ∧
  (∀ i (p : M) (s : ℝ), a (radians (s • b)) p ∈ (D i).source →
    let γ := fun t : ℝ => modelEquiv (D i (a (radians (t • b)) p))
    HasDerivAt γ (ξ i (γ s)) s) ∧
  ∀ i j,
    (∀ s x, a (radians s) ((D i).symm (modelEquiv.symm x)) ∈ (D j).source →
      ContDiffAt ℝ ∞ (fun p : Space × Domain => inChart D a i j (radians p.1) p.2) (s,x)) ∧
    ∀ t x, a t ((D i).symm (modelEquiv.symm x)) ∈ (D j).source →
      let F := inChart D a i j t
      (∀ u w, g i x u w = g j (F x) (fderiv ℝ F x u) (fderiv ℝ F x w)) ∧
      fderiv ℝ F x (ξ i x) = ξ j (F x) ∧
      (∀ u, η i x ![u] = η j (F x) ![fderiv ℝ F x u])

def actQ : C(Reduction.T,C(L,L)) := action chartData.choose chartData.choose_spec.2.1

theorem qTorus : ChartTorus DQ gQ xiQ etaQ actQ ![-4 + Real.sqrt 13,0,3] := by
  rw [← realized.1.1]
  obtain ⟨he,ha,hz,hs,hk,ho,_,_,hc,hi⟩ := contact_torus chartData covered positive equivariant
  refine ⟨he.injective,ha,hz,hs,hk,?_,fun i j =>
    (hi i.1 j.1 i.2 modelEquiv j.2 modelEquiv).2⟩
  intro i p s h
  have h' : orbit chartData.choose chartData.choose_spec.2.1 chosenCenter s p ∈ (DQ i).source := by
    rw [ho]
    exact h
  have hv := (hc i.1 i.2 modelEquiv).2.2.2.2.2.2.2 p s h'
  simp only [ho] at hv
  exact hv

theorem qJReeb (i : K) (x : Domain) :
    let F := liftChart chartData covered positive i.1 i.2 modelEquiv
    fderiv ℝ F x (xiQ i x) = Complex.I • i.1.eulerField chosenCenter (F x) :=
  levelXi_lift chartData covered positive i.1 i.2 modelEquiv x

theorem coneActQ (t : Reduction.T) (r : Ioi (0:ℝ)) (l : L) :
    twist t (positiveProduct dataQ (r,l)) = positiveProduct dataQ (r,actQ t l) :=
  Dynamics.commute chosenCenter t (Real.log r.val) l.val

theorem holomorphicQ (P : Patch ray) (t : Reduction.T) (z : W) (hz : z ∈ cylinder) (u : W) :
    let F := P.linearAction (compact t)
    P.write (F z) = twist t (P.write z) ∧
    F (Complex.I • u) = Complex.I • F u ∧
    ∀ w, Levi.normalizedMetric (chartData.choose ∘ P.write) (F z) (F u) (F w) =
      Levi.normalizedMetric (chartData.choose ∘ P.write) z u w := by
  intro F
  refine ⟨?_,map_smul F _ _,fun w => P.torus_isometry chartData.choose t
    (fun y hy => (chartData.choose_spec.2.2.2.2.2 P y hy).1) chartData.choose_spec.2.1 z hz u w⟩
  exact (P.write_diagonal (compact_torus t) hz).trans (compact_act t _)

#check inChart
#print axioms inChart
#check ChartTorus
#print axioms ChartTorus
#check actQ
#print axioms actQ
#check qTorus
#print axioms qTorus
#check qJReeb
#print axioms qJReeb
#check coneActQ
#print axioms coneActQ
#check holomorphicQ
#print axioms holomorphicQ
end P2Q
