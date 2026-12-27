import Isotropy
open Set Filter Topology P2B P3A
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [T2Space X]
  [MulAction T X] [ContinuousSMul T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (A : Atlas T X V) (p : X)

theorem exp_fix (v : E 3)
    (smooth : ∀ h : T, h • p ∈ (A.c p).source →
      DifferentiableAt ℝ (loc (A.c p) h) (A.c p p))
    (vel : HasDerivAt (fun t => A.c p (orbit v t • p)) 0 0) (s : ℝ) :
    orbit v s • p = p := by
  let c := A.c p
  let a := fun t => orbit v t • p
  have start : orbit v 0 = 1 := by funext j; simp [orbit]
  have a0 : a 0 = p := by simp [a,start]
  have co : Continuous (fun t => orbit v t) :=
    continuous_pi fun j => Circle.exp.continuous.comp (by fun_prop)
  have ca : Continuous a := co.smul continuous_const
  let O := a ⁻¹' c.source
  have op : IsOpen O := c.open_source.preimage ca
  have mem : (0:ℝ) ∈ O := by change a 0 ∈ c.source; rw [a0]; exact A.mem p
  have der (t : ℝ) (ht : t ∈ O) : HasDerivAt (fun r => c (a r)) 0 t := by
    have eq : (t - t) = 0 := sub_self _
    have dh : HasDerivAt (fun r => c (a r)) 0 (t-t) := eq.symm ▸ vel
    have ds : HasDerivAt (fun r => r - t) 1 t := (hasDerivAt_id' t).sub_const t
    have dv : HasDerivAt (fun r => c (a (r-t))) 0 t := by
      simpa [Function.comp_def] using dh.scomp (h := fun r => r-t) t ds
    have df : DifferentiableAt ℝ (loc c (orbit v t)) (c (a (t-t))) := by
      rw [eq,a0]; exact smooth _ ht
    have hh := df.hasFDerivAt.comp_hasDerivAt t dv
    rw [map_zero] at hh
    apply hh.congr_of_eventuallyEq
    have n : ∀ᶠ r in 𝓝 t, r-t ∈ O :=
      (continuous_id.sub continuous_const).continuousAt (op.mem_nhds (by simpa using mem))
    filter_upwards [n] with r hr
    change c (a r) = loc c (orbit v t) (c (a (r-t)))
    have add : orbit v t * orbit v (r-t) = orbit v r := by
      funext i
      simp only [orbit,Pi.mul_apply,← Circle.exp_add]
      congr 1
      ring
    rw [loc,c.left_inv (show a (r-t) ∈ c.source from hr)]
    simp only [a,← mul_smul,add]
  let Z := {t | a t = p}
  have zo : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have ht' : t ∈ O := by
      change a t ∈ c.source
      rw [show a t = p from ht]
      exact A.mem p
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds ht')
    have ct : t ∈ Metric.ball t r := Metric.mem_ball_self hr
    refine mem_of_superset (Metric.ball_mem_nhds t hr) ?_
    intro x hx
    have eq : c (a x) = c (a t) := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball t r).isPreconnected
      (fun z hz => (der z (sub hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (der z (sub hz)).deriv) hx ct
    exact (c.injOn (sub hx) ht' eq).trans ht
  have all := IsClopen.eq_univ (show IsClopen Z from
    ⟨isClosed_eq ca continuous_const,zo⟩) (show Z.Nonempty from ⟨0,a0⟩)
  exact (show s ∈ Z by rw [all]; trivial)

#check exp_fix
#print axioms exp_fix
end P3
