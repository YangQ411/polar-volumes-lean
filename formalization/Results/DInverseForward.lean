import Results.DInverseGraph
noncomputable section
namespace PolarVolumes.LocalLift.Inverse
open PolarVolumes.Linearization
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 14000
set_option synthInstance.maxHeartbeats 260000
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K G : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def WeakSolver (j : E →L[ℝ] H) (e : E) (m : E →L[ℝ] ℝ) (r : ℝ)
    (R : H × ℝ →L[ℝ] E × ℝ) : Prop :=
  ∀ (g : H) (b : ℝ) (x : E × ℝ), x = R (g,b) ↔
    m x.1 = b ∧ Equation j e r x.1 g x.2

def forward (i L : K →L[ℝ] G) (one : G) (n : K →L[ℝ] ℝ) (r : ℝ) :
    K × ℝ →L[ℝ] G × ℝ :=
  let p := ContinuousLinearMap.fst ℝ K ℝ
  let q := ContinuousLinearMap.snd ℝ K ℝ
  (((L + r • i).comp p) - q.smulRight one).prod (n.comp p)

theorem forward_apply (i L : K →L[ℝ] G) (one : G) (n : K →L[ℝ] ℝ) (r : ℝ)
    (u : K) (d : ℝ) :
    forward i L one n r (u,d) = (L u + r • i u - d • one, n u) := rfl

variable {j : E →L[ℝ] H} {e : E} {m : E →L[ℝ] ℝ} {r : ℝ}
    {R : H × ℝ →L[ℝ] E × ℝ} {q : G →L[ℝ] H} {one : G}
    {i L : K →L[ℝ] G} {n : K →L[ℝ] ℝ} {X : K → E}

structure Realizes (j : E →L[ℝ] H) (e : E) (m : E →L[ℝ] ℝ)
    (q : G →L[ℝ] H) (i L : K →L[ℝ] G) (one : G) (n : K →L[ℝ] ℝ)
    (X : K → E) : Prop where
  unit : q one = j e
  mass : ∀ u, q (i u) = j (X u)
  mean : ∀ u, n u = m (X u)
  weak : ∀ u y, ⟪q (L u), j y⟫ = -energy j (X u) y

theorem Realizes.equation (h : Realizes j e m q i L one n X) (r : ℝ) (u : K) (d : ℝ) :
    Equation j e r (X u) (q (L u + r • i u - d • one)) d := by
  intro y
  rw [map_sub,map_add,map_smul,map_smul,h.unit,h.mass,inner_sub_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,h.weak]

theorem Realizes.identify (h : Realizes j e m q i L one n X) (hj : DenseRange j)
    (hq : Function.Injective q) (hR : WeakSolver j e m r R)
    (u : K) (d : ℝ) (g : G) (b : ℝ) :
    forward i L one n r (u,d) = (g,b) ↔ (X u,d) = R (q g,b) := by
  rw [forward_apply,hR,Prod.mk.injEq,h.mean]
  constructor
  · rintro ⟨rfl,he⟩
    exact ⟨he,h.equation r u d⟩
  rintro ⟨he,hw⟩
  exact ⟨hq (force_identity hj (h.equation r u d) hw),he⟩

theorem Realizes.obtain_preimage (h : Realizes j e m q i L one n X) (hj : DenseRange j)
    (hq : Function.Injective q) (hR : WeakSolver j e m r R)
    {C : ℝ} (hc : ∀ x g d, Equation j e r x (q g) d →
      ∃ u, q (i u) = j x ∧ ‖u‖ ≤ C * (‖j x‖ + ‖g‖ + |d|))
    (g : G) (b : ℝ) :
    let v := R (q g,b)
    ∃ u, forward i L one n r (u,v.2) = (g,b) ∧ X u = v.1 ∧
      ‖u‖ ≤ C * (‖j v.1‖ + ‖g‖ + |v.2|) := by
  intro v
  have hw : Equation j e r v.1 (q g) v.2 := ((hR _ _ v).mp rfl).2
  obtain ⟨u,hm,hb⟩ := hc _ g _ hw
  have he := graph_identity (h.equation r u v.2) hw ((h.mass u).symm.trans hm)
  exact ⟨u,(h.identify hj hq hR u v.2 g b).mpr (Prod.ext he rfl),he,hb⟩

#print axioms Realizes.obtain_preimage
end PolarVolumes.LocalLift.Inverse
