import Extremal.TraceLabel
noncomputable section
namespace Extremal
open Set Filter Geo Geo.Transport Geo.Extend Geo.Transport.Window P3A P2B P3
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 11000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1400

variable {X Z V K : Type} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedSpace ℝ Z]
  [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z] [ChartedSpace Z X]
  [IsManifold 𝓘(ℝ,Z) ∞ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {p : X}
  {b : E 3} {r : X → ℝ} {q : Reference Z X K V b r}
  (h : q.Aligned p) (s : RawSide h.base)

theorem jet_d (v : Z) :
    HasDerivAt (fun t => jet h.base.A p (P2B.orbit (normal s) t) v)
      (leg s (Complex.I * (s.F.symm v).2.2)) 0 := by
  obtain ⟨⟨x,y,z⟩,rfl⟩ := s.F.surjective v
  rw [s.F.symm_apply_apply]
  let f : ℝ → E 2 × sideDisk := fun t => (x,rot1 (Circle.exp t) (y,z))
  have df : HasDerivAt f (0,Single.insert (Complex.I * z)) 0 :=
    (hasDerivAt_const _ x).prodMk (spin (y,z))
  have he : (fun t => jet h.base.A p (P2B.orbit (normal s) t) (s.F (x,y,z))) = s.F ∘ f := by
    funext t
    rw [normal_orbit,side_snd]
    change jet h.base.A h.base.p _ (s.F (x,y,z)) = _
    rw [s.rotation,ContinuousMulEquiv.apply_symm_apply]
    rfl
  rw [he]
  exact s.F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 df

theorem fixes (t : ℝ) : P2B.orbit (normal s) t • p = p := by
  rw [normal_orbit,side_snd]
  exact (s.B.e.symm (Circle.exp t)).property

theorem speed_zero (i : K) (hp : p ∈ (q.w i).c.source) :
    (q.w i).speed ((q.w i).c p) (normal s) = 0 := by
  have hv := (q.w i).velocity hp q.joint (normal s)
  simp only [fixes h s] at hv
  exact hv.unique (hasDerivAt_const _ _)

theorem speed_jet (i : K) (hp : p ∈ (q.w i).c.source) (v : Z) :
    let e := std Z p
    let f := q.w i
    fderiv ℝ (fun x => f.speed x (normal s)) (f.c p) (e.D f p v) =
      e.D f p (leg s (Complex.I * (s.F.symm v).2.2)) := by
  let e := std Z p
  let f := q.w i
  have he : p ∈ e.c.source := mem_chart_source _ _
  have dv := f.mixed q.joint (f.c.map_source hp) (normal s) (e.D f p v)
  have eq : (fun t => f.along (f.c p) (normal s) t (e.D f p v)) =
      (e.D f p) ∘ fun t => jet h.base.A p (P2B.orbit (normal s) t) v := by
    funext t
    let g := P2B.orbit (normal s) t
    have hg : g • p = p := fixes h s t
    have ht : g • p ∈ e.c.source := by rwa [hg]
    have hu : g • p ∈ f.c.source := by rwa [hg]
    have h₁ := e.pushBefore f f he hp q.joint hu
    have h₂ := e.pushAfter e f he q.joint ht hu
    rw [hg] at h₂
    change ((f.push f g p).comp (e.D f p)) v = ((e.D f p).comp (e.push e g p)) v
    rw [h₁,h₂]
  rw [eq] at dv
  exact dv.unique ((e.D f p).hasFDerivAt.comp_hasDerivAt 0 (jet_d h s v))

theorem leg_complex (z : ℂ) : -(Complex.I • leg s (Complex.I * z)) = leg s z := by
  rw [leg_val,leg_val,← smul_eq_mul, map_smul]
  change -(Complex.I • Complex.I • (s.W z : Z)) = _
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]

end Extremal
