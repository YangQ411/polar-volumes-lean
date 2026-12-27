import Fwd.IntrinsicLC
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Fwd.Warp
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 32768
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {g : Metric V} {C : Conn (T V)} {x : V}

theorem horizontalPart (h : Cone s g C) {p : T V} (hp : p ∈ region s) (u v : V) :
    (C p (hor u) (hor v)).2 = gamma C p.2 u v := by
  have e (w : V) :
      g p.2 (C p (hor u) (hor v)).2 w = g p.2 (gamma C p.2 u v) w := by
    have e₁ := koszul h hp (hor u) (hor v) (hor w)
    have e₂ := koszul h (within hp.2) (hor u) (hor v) (hor w)
    simp [hor,G,dG,leaf] at e₁ e₂
    unfold gamma leaf hor
    apply mul_left_cancel₀ (show p.1^2 ≠ 0 from pow_ne_zero 2 hp.1.ne')
    linarith only [e₁,congrArg (fun t : ℝ => p.1^2*t) e₂]
  by_contra neq
  have pos := h.pos _ hp.2 _ (sub_ne_zero.mpr neq)
  rw [map_sub (g p.2),sub_apply,e,sub_self] at pos
  exact lt_irrefl _ pos

theorem formula (h : Cone s g C) {p : T V} (hp : p ∈ region s) (u v : T V) :
    C p u v = (-p.1 * g p.2 u.2 v.2,
      u.1 • (p.1⁻¹ • v.2) + v.1 • (p.1⁻¹ • u.2) + gamma C p.2 u.2 v.2) := by
  let e (w : T V) : w = w.1 • rad + hor w.2 := by simp [rad,hor]
  have a : C p u v = u.1 • C p rad v + (v.1 • C p rad (hor u.2) + C p (hor u.2) (hor v.2)) := by
    conv_lhs =>
      rw [e u,map_add (C p),add_apply,map_smul (C p),smul_apply]
    congr 1
    conv_lhs =>
      rw [e v,map_add,map_smul,h.torsion _ hp (hor u.2) rad]
  rw [a,mixed h hp,mixed h hp,← add_assoc]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,horizontal h hp]
    simp [hor]
  · simp only [Prod.snd_add,Prod.smul_snd,horizontalPart h hp]
    rfl

#check formula
#print axioms formula
end Fwd.Warp
