import Results.LiftedAlgebra
noncomputable section
namespace PolarVolumes.Lifted
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 4000000

variable {K Q : Type} [TopologicalSpace K] [DiscreteTopology K] {w : K → K → ℝ} {p : K → Q}

def asBilinear {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : X → X → X)
    (h1 : ∀ u v z, b (u+v) z = b u z + b v z)
    (h2 : ∀ (c : ℝ) u v, b (c • u) v = c • b u v)
    (h3 : ∀ u v z, b u (v+z) = b u v + b u z)
    (h4 : ∀ (c : ℝ) u v, b u (c • v) = c • b u v)
    (h : ∀ u v, ‖b u v‖ ≤ 2 * ‖u‖ * ‖v‖) : X →L[ℝ] X →L[ℝ] X :=
  (LinearMap.mk₂ ℝ b h1 h2 h3 h4).mkContinuous₂ 2 h

abbrev Bilin (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] X →L[ℝ] X

def product (w : K → K → ℝ) (p : K → Q) : Bilin (X0 w p) :=
  asBilinear (X:=X0 w p) (times (w:=w) (p:=p))
    (fun u v z => xext (fun x => add_mul (val u x) (val v x) (val z x)))
    (fun c u v => xext (fun x => mul_assoc c (val u x) (val v x)))
    (fun u v z => xext (fun x => mul_add (val u x) (val v x) (val z x)))
    (fun c u v => xext (fun x => mul_left_comm (val u x) c (val v x)))
    (fun u v => xle (times u v) (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg u))
      (norm_nonneg v)) (mul_val u v) (mul_del u v))

theorem product_val (u v : X0 w p) (x : K) :
    val (product w p u v) x = val u x * val v x := rfl

#print axioms product
#print axioms product_val
end PolarVolumes.Lifted
