import Fwd.IntrinsicChange
import Fwd.IntrinsicTrace
import Fwd.IntrinsicSplit
import Results.HReebAction

open PolarVolumes PolarVolumes.Analytic.LinkIntegral PolarVolumes.ConeHessian
open scoped Topology ContDiff Real Manifold
noncomputable section
namespace Fwd.Warp
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 42000

/- No choice of a distinguished atlas. Use the actual manifold's chart at each point. -/
variable {M : Type} [TopologicalSpace M] [ChartedSpace Domain M]
abbrev D (i : M) := chartAt Domain i
def transChart (i j : M) (x : Domain) := D j ((D i).symm x)
def actChart (a : C(Reduction.T,C(M,M))) (i j : M) (t : Reduction.T) (x : Domain) :=
  D j (a t ((D i).symm x))

def PreservesAt (g g' : Metric Domain) (J J' : ComplexField Domain)
    (F : Domain → Domain) (x : Domain) : Prop :=
  ∀ r : ℝ, 0 < r →
    let d := fderiv ℝ (extend F) (r,x)
    (∀ u v, G g (r,x) u v = G g' (r,F x) (d u) (d v)) ∧
    ∀ u, d (J (r,x) u) = J' (r,F x) (d u)

def LevelMap (g g' : Metric Domain) (J J' : ComplexField Domain)
    (F : Domain → Domain) (x : Domain) : Prop :=
  (∀ u w, g x u w = g' (F x) (fderiv ℝ F x u) (fderiv ℝ F x w)) ∧
    fderiv ℝ F x (xi J x) = xi J' (F x) ∧
    ∀ u, form g J x ![u] = form g' J' (F x) ![fderiv ℝ F x u]

variable (g : M → Metric Domain) (C : M → Conn (T Domain)) (J : M → ComplexField Domain)
    (a : C(Reduction.T,C(M,M))) (b : Space)

/-- LC and parallel J on a positive cone, in any adapted coordinate system.
    The connection gluing identity is precisely the connection transformation on the cone.
    No level connection, level curvature value or contact hypothesis occurs here. -/
structure Input : Prop where
  manifold : IsManifold 𝓘(ℝ, Domain) ∞ M
  cone : ∀ i : M, Cone (D i).target (g i) (C i)
  kaehler : ∀ i : M, Parallel (D i).target (g i) (C i) (J i)
  flat : ∀ i : M, ∀ p ∈ region (D i).target, RicciFlat (C i) p
  overlap : ∀ i j : M, ∀ x ∈ ((D i).symm.trans (D j)).source,
    let F := transChart i j
    ContDiffAt ℝ ∞ F x ∧ PreservesAt (g i) (g j) (J i) (J j) F x ∧
    ∀ r : ℝ, 0 < r →
      let d := fderiv ℝ (extend F) (r,x)
      ∀ u v, d (C i (r,x) u v) = hor (fderiv ℝ (fun t => fderiv ℝ F t v.2) x u.2) +
        C j (r,F x) (d u) (d v)
  effective : Function.Injective a
  mul : ∀ t s p, a (t+s) p = a t (a s p)
  neutral : ∀ p, a 0 p = p
  smooth : ∀ i j : M, ∀ s x, x ∈ (D i).target → a (radians s) ((D i).symm x) ∈ (D j).source →
    ContDiffAt ℝ ∞ (fun p : Space × Domain => actChart a i j (radians p.1) p.2) (s,x)
  action : ∀ i j : M, ∀ t x, x ∈ (D i).target → a t ((D i).symm x) ∈ (D j).source →
    PreservesAt (g i) (g j) (J i) (J j) (actChart a i j t) x
  generator : ∀ i p : M, ∀ s : ℝ, a (radians (s • b)) p ∈ (D i).source →
    let orbit := fun t : ℝ => D i (a (radians (t • b)) p)
    HasDerivAt (leaf ∘ orbit) (J i (leaf (orbit s)) rad) s

def Level (g₀ : Metric Domain) (C₀ : Conn (T Domain)) (J₀ : ComplexField Domain)
    (x : Domain) : Prop :=
  ContDiffAt ℝ ∞ g₀ x ∧ (∀ u v, g₀ x u v = g₀ x v u) ∧
  (∀ u : Domain, u ≠ 0 → 0 < g₀ x u u) ∧
  (∀ r : ℝ, 0 < r → ∀ u v, C₀ (r,x) u v = (-r * g₀ x u.2 v.2,
    u.1 • (r⁻¹ • v.2) + v.1 • (r⁻¹ • u.2) + gamma C₀ x u.2 v.2)) ∧
  (∀ w u v, gamma C₀ x w u = gamma C₀ x u w ∧
    fderiv ℝ (fun y => g₀ y u v) x w =
      g₀ x (gamma C₀ x w u) v + g₀ x u (gamma C₀ x w v)) ∧
  Einstein g₀ C₀ x ∧
  ContDiffAt ℝ ∞ (xi J₀) x ∧ ContDiffAt ℝ ∞ (form g₀ J₀) x ∧
  J₀ (leaf x) rad = hor (xi J₀ x) ∧
  form g₀ J₀ x ![xi J₀ x] = 1 ∧
  (∀ u, form g₀ J₀ x ![u] = g₀ x (xi J₀ x) u) ∧
  (∀ u v, extDeriv (form g₀ J₀) x ![u,v] = 2 * g₀ x (J₀ (leaf x) (hor u)).2 v) ∧
  (∀ u, (form g₀ J₀ x ![u] = 1 ∧ ∀ w, extDeriv (form g₀ J₀) x ![u,w] = 0) ↔
    u = xi J₀ x) ∧
  ∀ u, u ≠ 0 → form g₀ J₀ x ![u] = 0 →
    ∃ w, form g₀ J₀ x ![w] = 0 ∧ 0 < extDeriv (form g₀ J₀) x ![u,w]

structure Output : Prop where
  manifold : IsManifold 𝓘(ℝ, Domain) ∞ M
  dimension : Module.finrank ℝ Domain = 5
  sasaki : ∀ i : M, Cone (D i).target (g i) (C i) ∧
    Parallel (D i).target (g i) (C i) (J i)
  level : ∀ i : M, ∀ x ∈ (D i).target, Level (g i) (C i) (J i) x
  transition : ∀ i j : M, ∀ x ∈ ((D i).symm.trans (D j)).source,
    let F := transChart i j
    ContDiffAt ℝ ∞ F x ∧ LevelMap (g i) (g j) (J i) (J j) F x ∧
    ∀ u v, fderiv ℝ F x (gamma (C i) x u v) =
      fderiv ℝ (fun t => fderiv ℝ F t v) x u +
        gamma (C j) (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)
  effective : Function.Injective a
  mul : ∀ t s p, a (t+s) p = a t (a s p)
  neutral : ∀ p, a 0 p = p
  onto : Function.Surjective radians
  periods : ∀ s, (∀ p, a (radians s) p = p) ↔ ∀ i, ∃ k : ℤ, s i = 2*π*k
  smooth : ∀ i j : M, ∀ s x, x ∈ (D i).target → a (radians s) ((D i).symm x) ∈ (D j).source →
    ContDiffAt ℝ ∞ (fun p : Space × Domain => actChart a i j (radians p.1) p.2) (s,x)
  action : ∀ i j : M, ∀ t x, x ∈ (D i).target → a t ((D i).symm x) ∈ (D j).source →
    LevelMap (g i) (g j) (J i) (J j) (actChart a i j t) x
  reeb : ∀ i p : M, ∀ s : ℝ, a (radians (s • b)) p ∈ (D i).source →
    let orbit := fun t : ℝ => D i (a (radians (t • b)) p)
    HasDerivAt orbit (xi (J i) (orbit s)) s

theorem dimension : Module.finrank ℝ Domain = 5 := by
  simp [Domain,Area.Plane,Space,Module.finrank_prod]

theorem localResult (h : Input g C J a b) (i : M) (x : Domain) (hx : x ∈ (D i).target) :
    Level (g i) (C i) (J i) x := by
  let t := h.cone i
  let j := h.kaehler i
  refine ⟨t.smooth _ hx,t.symm _ hx,t.pos _ hx,fun r hr =>
    formula t (p:=(r,x)) ⟨hr,hx⟩,levelLC t hx,
    einstein t hx dimension (h.flat i _ (within hx)),
    smoothXi j hx,formSmooth t j hx,tangent j hx,unit j hx,fun _ => rfl,
    fun u v => (formD t j hx u v).trans (exterior t j hx u v),?_,?_⟩
  · intro u
    simp only [formD t j hx]
    exact reeb t j hx u
  · intro u hu he
    obtain ⟨w,hw,hw'⟩ := contact t j hx u hu he
    exact ⟨w,hw,(formD t j hx u w).symm ▸ hw'⟩

end Fwd.Warp

namespace Fwd
open Warp
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 42000
set_option synthInstance.maxHeartbeats 450000
variable {M : Type} [TopologicalSpace M] [ChartedSpace Domain M]

theorem coneDictionary (g : M → Metric Domain) (C : M → Conn (T Domain))
    (J : M → ComplexField Domain) (a : C(Reduction.T,C(M,M))) (b : Space)
    (h : Input g C J a b) : Output g C J a b := by
  refine ⟨h.manifold,dimension,fun i => ⟨h.cone i,h.kaehler i⟩,localResult g C J a b h,
    ?_,h.effective,h.mul,h.neutral,radians_surjective,?_,h.smooth,?_,?_⟩
  · intro i j x hx
    obtain ⟨hf,hp,hc⟩ := h.overlap i j x hx
    have d := hf.differentiableAt (by simp)
    exact ⟨hf,restrictMap d (hp 1 one_pos),restrictLC d (hc 1 one_pos)⟩
  · intro s
    rw [← radians_period]
    refine ⟨fun e => h.effective ?_,fun e p => ?_⟩
    · apply ContinuousMap.ext
      exact fun p => (e p).trans (h.neutral p).symm
    · rw [e]
      exact h.neutral p
  · intro i j t x hx hy
    obtain ⟨s,rfl⟩ := radians_surjective t
    have d : DifferentiableAt ℝ (actChart a i j (radians s)) x :=
      ((h.smooth i j s x hx hy).differentiableAt (by simp)).comp x
        ((differentiableAt_const s).prodMk (differentiableAt_id))
    exact restrictMap d (h.action i j _ x hx hy 1 one_pos)
  · intro i p s hs
    have t := h.generator i p s hs
    exact (ContinuousLinearMap.snd ℝ ℝ Domain).hasFDerivAt.comp_hasDerivAt s t

#check coneDictionary
#print axioms coneDictionary
end Fwd
