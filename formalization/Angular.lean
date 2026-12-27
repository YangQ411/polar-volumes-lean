import Fields

open P3A P2B P4 P6 Set Filter Topology
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  {d : Point X V} {b : E 3} {M : X → P6.Dual} {e : OpenPartialHomeomorph X V}

private def turn (i : Bool) (t : ℝ) : K2 :=
  if i then (Circle.exp t, 1) else (1, Circle.exp t)

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X] in
private theorem turn_gen (a : Frame d b) (i : Bool) (t : ℝ) :
    P2B.orbit (gen a i) t = (coordinates a.B).symm (1, turn i t) := by
  apply (coordinates a.B).injective
  change coordinates a.B (wind (a.B.U (0,coordZ (if i then 0 else 1))) t) = _
  rw [← (a.B.axis_primitive _).2, coordinates_axis, MulEquiv.apply_symm_apply]
  cases i <;> rfl

private theorem turn_deriv (i : Bool) (v : D) :
    HasDerivAt (fun t => rot (turn i t) v) (P5.insert i (Complex.I * P5.axis i v)) 0 := by
  have hd (z : ℂ) : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ) * z) (Complex.I * z) 0 := by
    simpa [Circle.coe_exp] using
      (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const z)
  cases i <;> simp [turn, rot, P5.insert, P5.axis]
  · exact (hasDerivAt_const _ v.1).prodMk ((hasDerivAt_const _ v.2.1).prodMk (hd v.2.2))
  · exact (hasDerivAt_const _ v.1).prodMk ((hd v.2.1).prodMk (hasDerivAt_const _ v.2.2))

/-- The positively oriented period generator differentiates the actual action,
including when the corresponding coordinate vanishes. -/
theorem angular (q : Fields d b M e) (a : Frame d b) (ha : Linearizes a e)
    (i : Bool) (v : D) (h : lin a v ∈ e.target) :
    (q.data _ h).X (gen a i) (lin a v) = a.L (P5.insert i (Complex.I * P5.axis i v)) := by
  have vel := (q.data _ h).orbit (gen a i)
  rw [q.point] at vel
  have hd := (dlin a _).comp_hasDerivAt (0 : ℝ) (turn_deriv i v)
  have mem : ∀ᶠ t in 𝓝 (0 : ℝ), lin a (rot (turn i t) v) ∈ e.target :=
    hd.continuousAt (e.open_target.mem_nhds (by
      cases i <;> simpa [Function.comp_def, turn, rot] using h))
  apply vel.unique
  apply hd.congr_of_eventuallyEq
  apply (q.action _ h (gen a i)).trans
  filter_upwards [mem] with t ht
  change e (P2B.orbit (gen a i) t • disk a e v) = lin a (rot (turn i t) v)
  rw [turn_gen, ← rotate_disk a ha _ v h, disk, e.right_inv ht]

#check angular
#print axioms angular
end P3
