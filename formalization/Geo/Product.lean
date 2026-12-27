import Geo.Atlas

noncomputable section
open P2B P3 P3A Set Module Topology Filter
open scoped ContDiff Manifold

namespace Geo
open Extend
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4500
variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {m : Y → P6.Dual} {y : Y}

structure Product (I : ModelWithCorners ℝ E' A) (m : Y → P6.Dual) (y : Y) where
  O : Set P6.Dual
  op : IsOpen O
  center : m y ∈ O
  phase : Y → P6.Tor
  inverse : P6.Tor × P6.Dual → Y
  smooth : ContMDiffOn I torModel ∞ phase (m ⁻¹' O)
  ext : ContMDiffOn (torModel.prod 𝓘(ℝ,P6.Dual)) I ∞ inverse (univ ×ˢ O)
  left : ∀ x, m x ∈ O → inverse (phase x,m x) = x
  right : ∀ t v, v ∈ O → v ∈ range m → phase (inverse (t,v)) = t ∧ m (inverse (t,v)) = v
  action : ∀ (g : T) x, m x ∈ O → phase (g • x) = (S0 g).1 * phase x

variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ}
  [ConnectedSpace X] [T2Space X] [ContinuousSMul T X] [FaithfulSMul T X]
  [ContinuousSMul T Y] [TopologicalSpace.PseudoMetrizableSpace X] {i : Y → X}

theorem productAt (l : Level i M b) (gl : Global (M ∘ i))
    (fr : FrameAt i l.pr b M r I y) (triv : MulAction.stabilizer T y = ⊥) :
    Nonempty (Product I (M ∘ i) y) := by
  obtain ⟨W,g,j,n,t,fd,ch,man,D,hy,⟨c⟩,hi,hp⟩ := fr
  let : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have hr : finrank ℝ D.K = 0 := by
    have hh : D.H = ⊥ := (l.stab (d := D) hy).symm.trans triv
    have hk : D.K = ⊥ := by
      apply bot_unique
      intro u hu
      have ha := (D.infinitesimal u).mp hu
      rw [hh] at ha
      change u = 0
      funext k
      change u k = 0
      by_contra hn
      have eq : Circle.exp (Real.pi / u k * u k) = 1 :=
        congrFun (show P2B.orbit u (Real.pi / u k) = 1 from ha _) k
      rw [div_mul_cancel₀ _ hn] at eq
      have h1 := congrArg (fun z : Circle => (z:ℂ)) eq
      simp [Circle.coe_exp,Complex.exp_pi_mul_I] at h1
      norm_num at h1
    rw [hk,finrank_bot]
  obtain ⟨_,σ,R,Φ,q,_,h,read,hW,sub⟩ := freeModel c hr l hy
  let O := coords ⁻¹' Metric.ball (coords (M (i y))) R
  let m := M ∘ i
  let phase := fun x => (Φ.symm (i x)).1
  let inv := fun p : P6.Tor × P6.Dual => l.pr (Φ (p.1,coords p.2))
  have inS (s : P6.Tor) {v} (hv : v ∈ O) : (s,coords v) ∈ Φ.source := by
    rw [h.source]
    exact ⟨mem_univ _,hv⟩
  have eq (s) (v) (hv : v ∈ O) : M (Φ (s,coords v)) = v :=
    coordinates_ext (read _ (inS s hv))
  have rt (s) (v) (hv : v ∈ O) (hm : v ∈ range m) :
      i (inv (s,v)) = Φ (s,coords v) := by
    obtain ⟨x,rfl⟩ := hm
    exact l.right _ (by rw [eq s _ hv]; exact l.unit x)
  have into : MapsTo i (m ⁻¹' O) Φ.target := by
    intro x hx
    have he : m (inv (1,m x)) = m x := by unfold m; rw [Function.comp_apply,rt 1 _ hx (mem_range_self _),eq _ _ hx]
    obtain ⟨u,hu⟩ := gl.orbit_iff.mp he.symm
    rw [←hu,l.compat,rt _ _ hx (mem_range_self _)]
    exact h.inv _ (Φ.map_source (inS _ hx))
  refine ⟨O,Metric.isOpen_ball.preimage coordinates_cont,Metric.mem_ball_self (x := coords (M (i y))) h.pos,
    phase,inv,?_,?_,?_,?_,?_⟩
  · exact contMDiff_fst.comp_contMDiffOn (Φ.symm.contMDiffOn.comp hi.contMDiffOn into)
  · have sc : ContDiff ℝ ∞ coords := contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const
    have hs : ContMDiff (torModel.prod 𝓘(ℝ,P6.Dual)) Extend.freeModel ∞
        (fun p : P6.Tor × P6.Dual => (p.1,coords p.2)) :=
      contMDiff_fst.prodMk (sc.contMDiff.comp contMDiff_snd)
    exact hp.comp_contMDiffOn (Φ.contMDiffOn.comp hs.contMDiffOn (fun x hx => inS _ hx.2))
  · intro x hx
    have hx' := into (show x ∈ m ⁻¹' O from hx)
    have he := read _ (Φ.map_target hx')
    rw [Φ.right_inv hx'] at he
    change l.pr (Φ ((Φ.symm (i x)).1,coords (M (i x)))) = x
    rw [he]; exact (congrArg l.pr (Φ.right_inv hx')).trans (l.left x)
  · intro s v hv hm
    change (Φ.symm (i (inv (s,v)))).1 = s ∧ M (i (inv (s,v))) = v
    rw [rt s v hv hm]
    exact ⟨congrArg Prod.fst (Φ.left_inv (inS s hv)),eq _ _ hv⟩
  · intro u x hx
    unfold phase
    rw [l.compat]
    exact congrArg Prod.fst (h.inverse u _ (into (show x ∈ m ⁻¹' O from hx)))
end Geo
#print axioms Geo.productAt
