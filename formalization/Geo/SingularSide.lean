import Geo.Singular
noncomputable section
open P3A P2B P3 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo.Singular
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {y : Y} {W : Finset (Z 3)}
  {m : Y → P6.Dual} {b : E 3} {n k : Z 3}

open Extend SectionSide

def fixedAxis (n : Z 3) (Y : Type*) [MulAction T Y] : Set Y :=
  {x | ∀ t : ℝ, wind n t • x = x}

def cut (U : Set SectionSide.D) : Set SectionSide.D := {z ∈ U | z.2 ≠ 0}

/-- The side chart on the link, retaining the action in its moving frame.
The chart base U is open in ℝ × ℂ, with the whole complex-zero axis removed
in the free part. -/
structure Side (I : ModelWithCorners ℝ E' A) (m : Y → P6.Dual) (W : Finset (Z 3))
    (y : Y) (n : Z 3) where
  f : PartialDiffeomorph SectionSide.model I (K2 × SectionSide.D) Y ∞
  U : Set SectionSide.D
  opened : IsOpen U
  source : f.source = univ ×ˢ U
  center : y ∈ f.target
  atCenter : actives W (m y) = {n}
  split : T ≃* K2 × Circle
  axis : ∀ t, split (wind n t) = (1,Circle.exp t)
  stable : ∀ g : T, MapsTo (fun x => g • x) f.target f.target
  inverse : ∀ g : T, ∀ x ∈ f.target, f.symm (g • x) =
    ((split g).1 * (f.symm x).1,(f.symm x).2.1,((split g).2 : ℂ) * (f.symm x).2.2)
  energy : ∀ x ∈ f.target, m x (ivec n) = P6.energy (f.symm x).2.2
  labels : ∀ x ∈ f.target, actives W (m x) ⊆ {n}

variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  {d : Base X V} {M : X → P6.Dual} {r : X → ℝ} {i : Y → X}
variable [T2Space X] [ConnectedSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [IsManifold 𝓘(ℝ,V) ∞ X] [ContinuousSMul T X] [FaithfulSMul T X]

variable [ContinuousSMul T Y] [CompleteSpace V]

open SectionSide in
theorem sideOverlap (l : Level i M b) (p : Stratified (M ∘ i) b W)
    (c : AtUnit d b M r) (hr : finrank ℝ d.K = 1) (hy : d.p = i y)
    (hi : ContMDiff I 𝓘(ℝ,V) ∞ i) (hp : ContMDiff 𝓘(ℝ,V) I ∞ l.pr) :
    ∃ n, Nonempty (Side I (M ∘ i) W y n) := by
  obtain ⟨B,σ,R,Φ,q,hσ,tube,read,hw,sub⟩ := Geo.sideModel c hr l hy
  let n := B.U (1,0)
  have hv : M (i y) (ivec n) = 0 := by rw [← hy]; exact c.level_zero _ B.member
  obtain ⟨u,f,src,tgt,forward,_,inv⟩ := SectionSide.link l hi hp B hv Φ read
  let center : sideDisk := (along B (M (i y)),0)
  let U := u.raise ⁻¹' Metric.ball center R
  have atCenter : actives W (M (i y)) = {n} := by
    rw [← show q.W = {n} from hw]
    exact Finset.ext (fun k => mem_actives.trans (p.active y q k).symm)
  refine ⟨n,⟨⟨f,U,Metric.isOpen_ball.preimage u.smoothRaise.continuous,?_,?_,atCenter,
    S1 B,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [src,tube.source]
    rfl
  · rw [tgt]
    exact sub q.mem
  · intro t
    rw [← B.axis,← side_snd (B := B),(S1 B).apply_symm_apply]
  · intro g x hx
    rw [tgt] at hx ⊢
    change i (g • x) ∈ Φ.target
    rw [l.compat]
    exact tube.inv g hx
  · intro g x hx
    rw [tgt] at hx
    simp only [inv,Function.comp_apply,l.compat,tube.inverse _ _ hx]
    rfl
  · intro x hx
    have ef := (forward _ (f.map_target hx)).2.1
    rw [f.right_inv hx] at ef
    exact ef
  · intro x hx
    rw [tgt] at hx
    apply active_subset (y := y) p atCenter (mem_range_self x)
    let ray := fun v : P6.Dual => (along B v,(Real.sqrt (2 * v (ivec n)) : ℂ))
    have hc : Continuous ray := (along_cont _).prodMk (by fun_prop)
    have near : ray (M (i x)) ∈ Metric.ball center R := by
      let a := Φ.symm (i x)
      have ha : a ∈ Φ.source := Φ.map_target hx
      obtain ⟨e₁,e₂⟩ := read a ha
      have eq : Φ a = i x := Φ.right_inv hx
      rw [eq] at e₁ e₂
      rw [tube.source] at ha
      have h : a ∈ P4.cyl K2 center R := ha
      have abs : ‖(Real.sqrt (2 * (‖a.2.2‖^2/2)) : ℂ)‖ = ‖a.2.2‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
          show (2:ℝ) * (‖a.2.2‖ ^ 2 / 2) = ‖a.2.2‖ ^ 2 by ring,Real.sqrt_sq (norm_nonneg _)]
      have hm := h.2
      change a.2 ∈ Metric.ball center R at hm
      simp only [ray,center,Metric.mem_ball,Prod.dist_eq,dist_zero_right,n,e₁,e₂,abs] at hm ⊢
      exact hm
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨ray ⁻¹' Metric.ball center R,
      (Metric.isOpen_ball.preimage hc).mem_nhds near,?_⟩
    rintro v ⟨h,hb,hpos⟩
    have hm : (1,ray v) ∈ Φ.source := by rw [tube.source]; exact ⟨trivial,h⟩
    have he : M (Φ (1,ray v)) = v := by
      apply along_ext B (read _ hm).1
      exact (read _ hm).2.trans (P6.energy_root (hpos n (Finset.mem_singleton_self _)))
    exact ⟨l.pr (Φ (1,ray v)),by rw [Function.comp_apply,l.right _ (by rw [he,hb]),he]⟩

#check sideOverlap
#print axioms sideOverlap
end Geo.Singular
