import Geo.Output
import Geo.ForwardLink
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3500
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
open P2B P3A

def inclusion (m : M) : ℝ × M := (0,m)
def radius (p : ℝ × M) : ℝ := Real.exp p.1

def polar : (ℝ × M) ≃ₜ (Ioi (0:ℝ) × M) where
  toFun p := (⟨radius p,Real.exp_pos _⟩,p.2)
  invFun p := (Real.log p.1.val,p.2)
  left_inv _ := Prod.ext (Real.log_exp _) rfl
  right_inv p := Prod.ext (Subtype.ext (Real.exp_log p.1.property)) rfl
  continuous_toFun := (continuous_fst.rexp.subtype_mk _).prodMk continuous_snd
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).log
    (fun p => p.1.property.ne')).prodMk continuous_snd

structure Geometry (μ : ℝ × M → P6.Dual) (u : E 3) (W : Finset (Z 3))
    [MulAction T M] [MulAction T (ℝ × M)] : Prop where
  out : Output 𝓘(ℝ,Coord) inclusion Prod.snd μ radius u W
  level : ∃ l : Level inclusion μ u, l.pr = Prod.snd
  unit : ∀ y : M, radius (inclusion y) = 1
  inv : ∀ t : T, ∀ x, μ (t • x) = μ x
  reeb : ∀ x, μ x u = radius x ^ 2 / 2
  cont : Continuous μ

theorem fromFrames (h : Link k D g ξ η a b ν) (μ : ℝ × M → P6.Dual) (u : E 3)
    (hc : Continuous μ) (hl : ∀ p, μ p u = radius p^2 / 2)
    (hs : ∀ p, μ p = radius p^2 • μ (inclusion p.2)) :
    let _ := h.action
    let _ := h.coneAction
    (∀ t : T, ∀ x, μ (t • x) = μ x) →
    (∀ y, FrameAt inclusion Prod.snd u μ radius 𝓘(ℝ,Coord) y) →
    ∃ W, Geometry μ u W := by
  let _ := h.action
  let _ := h.coneAction
  dsimp only
  intro hi fr
  let _ := h.compact
  let _ := h.connected
  let _ := h.t2
  let _ := h.count
  let _ := h.continuous
  let _ := h.coneContinuous
  let _ := h.coneFaithful
  have u0 : ∀ y : M, radius (inclusion y) = 1 := fun y => Real.exp_zero
  have rt (x) (hx : μ x u = 1/2) : inclusion x.2 = x := by
    rw [hl] at hx
    have he : radius x = 1 := by
      have hp : 0 < radius x := Real.exp_pos _
      nlinarith
    exact Prod.ext (Real.exp_injective (Real.exp_zero.trans he.symm)) rfl
  let l : Level inclusion μ u :=
    ⟨Prod.snd, continuous_const.prodMk continuous_id,continuous_snd,fun _ => rfl,
     fun y => by rw [hl,u0,one_pow],rt,fun _ _ => rfl,hi,hc⟩
  have rad : Radial (μ ∘ inclusion) μ radius l.pr :=
    ⟨fun _ => Real.exp_pos _,fun _ _ he h2 => Prod.ext (Real.exp_injective he) h2,
      fun s hp y => ⟨(Real.log s,y),Real.exp_log hp,rfl⟩,fun _ _ => rfl,fun _ _ => rfl,hs⟩
  obtain ⟨W,o⟩ := assemble l rad polar.isOpenMap u0 fr
  exact ⟨W,o,⟨l,rfl⟩,u0,hi,hl,hc⟩
end Geo.Forward
#print axioms Geo.Forward.fromFrames
