import Results.AnalyticChart
import Results.Equivariance

noncomputable section
namespace PolarVolumes.Analytic
open Toric Moment Set
open PentagonToric (Vec)
open scoped Classical Manifold ContDiff
variable {ι : Type} {v : ι → Vec}

def torus : Set W := {t | ∀ i, t i ≠ 0}
def χ (t : W) (m : Vec) : ℂ := t 0 ^ m.1 * t 1 ^ m.2.1 * t 2 ^ m.2.2

theorem χ_ne {t : W} (ht : t ∈ torus) (m : Vec) : χ t m ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (ht 0)) (zpow_ne_zero _ (ht 1)))
    (zpow_ne_zero _ (ht 2))

theorem χ_add {t : W} (ht : t ∈ torus) (m n : Vec) :
    χ t (m+n) = χ t m * χ t n := by
  simp only [χ,Prod.fst_add,Prod.snd_add,zpow_add₀ (ht _)]
  ring

theorem χ_scale (t : W) (m : Vec) (n : ℤ) :
    χ t (n • m) = χ t m ^ n := by
  change χ t (n • m.1,n • m.2.1,n • m.2.2) = _
  simp only [χ,zsmul_eq_mul,mul_zpow]
  simp only [← zpow_mul,Int.cast_id,mul_comm n]

theorem χ_mul (t u : W) (m : Vec) :
    χ (t * u) m = χ t m * χ u m := by
  simp only [χ,Pi.mul_apply,mul_zpow]; ring

def act (t : W) (ht : t ∈ torus) (x : target v) : target v :=
  ⟨fun a => χ t a.val * x.val a, by
    obtain ⟨⟨F,hF⟩,a,ha,hn⟩ := x.property
    let g : Multiplicative (lattice v) →* ℂ := {
      toFun := fun a => χ t a.toAdd.val * charValue F a.toAdd
      map_one' := by
        change χ t 0 * charValue F 0 = 1
        simp [χ,char_zero]
      map_mul' := by
        intro a b
        change χ t (a.toAdd.val + b.toAdd.val) * charValue F (a.toAdd + b.toAdd) = _
        rw [χ_add ht,char_add,mul_mul_mul_comm] }
    refine ⟨⟨AddMonoidAlgebra.lift ℂ ℂ (lattice v) g,fun a => ?_⟩,a,ha,mul_ne_zero (χ_ne ht _) hn⟩
    rw [AddMonoidAlgebra.lift_single,one_smul]
    exact congrArg (χ t a.val * ·) (hF a)⟩

theorem act_one (x : target v) : act 1 (fun _ => one_ne_zero) x = x := by
  apply Subtype.ext
  funext a
  simp [act,χ]

theorem act_mul (t u : W) (ht : t ∈ torus) (hu : u ∈ torus) (x : target v) :
    act (t*u) (fun i => mul_ne_zero (ht i) (hu i)) x = act t ht (act u hu x) := by
  apply Subtype.ext
  funext a
  simp [act,χ_mul,mul_assoc]

def units (t : Fin 3 → ℂˣ) (i : Fin 3) := (t i).val
@[instance_reducible] def torusAction (v : ι → Vec) : MulAction (Fin 3 → ℂˣ) (target v) where
  smul t := act (units t) (fun i => (t i).ne_zero)
  one_smul := act_one
  mul_smul t u := act_mul (units t) (units u) (fun i => (t i).ne_zero) (fun i => (u i).ne_zero)


def compact (t : Reduction.T) : W := fun i => Reduction.Patch.exp (t i)

theorem compact_torus (t : Reduction.T) : compact t ∈ torus := by
  intro i
  exact norm_ne_zero_iff.mp (by simp [compact])

theorem compact_χ (t : Reduction.T) (m : Vec) : χ (compact t) m = chi t m := by
  simp [compact,χ,chi,Reduction.Patch.exp,AddCircle.toCircle_add,AddCircle.toCircle_zsmul]

theorem compact_act (t : Reduction.T) (x : target v) :
    act (compact t) (compact_torus t) x = twist t x := by
  apply Subtype.ext
  funext a
  exact congrArg (· * x.val a) (compact_χ t a.val)

namespace Patch
variable (P : Patch v)
def weights : Fin 3 → Vec := ![cross (v P.j) P.c,cross P.c (v P.i),P.w.val]
def diagonal (t z : W) : W := fun i => χ t (P.weights i) * z i

theorem diagonal_cylinder {t z : W} (ht : t ∈ torus) (hz : z ∈ cylinder) :
    P.diagonal t z ∈ cylinder := mul_ne_zero (χ_ne ht _) hz

theorem character_factor {t : W} (ht : t ∈ torus) (a : lattice v) :
    χ t a.val = χ t (P.weights 0) ^ (P.f a).1 * χ t (P.weights 1) ^ (P.f a).2.1 *
      χ t (P.weights 2) ^ (P.f a).2.2 := by
  conv_lhs => rw [← reconstruct _ _ _ P.hd a.val]
  simp only [expand,χ_add ht,χ_scale]
  rw [← zpow_natCast,← zpow_natCast]
  have h1 : ((P.f a).1 : ℤ) = ev (v P.i) a.val := Int.toNat_of_nonneg (a.property P.i)
  have h2 : ((P.f a).2.1 : ℤ) = ev (v P.j) a.val := Int.toNat_of_nonneg (a.property P.j)
  rw [h1,h2]
  rfl

variable [Fintype ι]

theorem write_diagonal {t z : W} (ht : t ∈ torus) (hz : z ∈ cylinder) :
    P.write (P.diagonal t z) = act t ht (P.write z) := by
  apply Subtype.ext
  funext a
  change (P.write _).val a = χ t a.val * (P.write z).val a
  rw [P.write_val _ (P.diagonal_cylinder ht hz),P.write_val _ hz,P.character_factor ht]
  simp only [monomial,coeff,diagonal,mul_pow,mul_zpow]
  ring

omit [Fintype ι] in
theorem preserves {t : W} (ht : t ∈ torus) (x : target v) :
    act t ht x ∈ P.source ↔ x ∈ P.source :=
  ⟨fun h => right_ne_zero_of_mul h,fun h => mul_ne_zero (χ_ne ht _) h⟩

theorem read_act {t : W} (ht : t ∈ torus) (x : target v) (hx : x ∈ P.source) :
    P.read (act t ht x) = P.diagonal t (P.read x) := by
  have e := P.write_diagonal ht (show P.read x ∈ cylinder from hx)
  rw [P.write_read x hx] at e
  rw [← e,P.read_write _ (P.diagonal_cylinder ht hx)]

theorem equivariant (Q : Patch v) {z t : W} (hz : z ∈ P.overlap Q) (ht : t ∈ torus) :
    P.transition Q (P.diagonal t z) = Q.diagonal t (P.transition Q z) := by
  rw [transition,P.write_diagonal ht hz.1,Q.read_act ht (P.write z) hz.2]
  rfl

omit [Fintype ι] in
theorem analytic_diagonal (t z : W) (ht : t ∈ torus) :
    AnalyticAt ℂ (fun p : W × W => P.diagonal p.1 p.2) (t,z) := by
  have he (i : Fin 3) : AnalyticAt ℂ (fun p : W × W => p.1 i) (t,z) :=
    (show W →L[ℂ] ℂ from ContinuousLinearMap.proj i).analyticAt _
      |>.comp (ContinuousLinearMap.fst ℂ W W |>.analyticAt _)
  have hf (i : Fin 3) : AnalyticAt ℂ (fun p : W × W => p.2 i) (t,z) :=
    (show W →L[ℂ] ℂ from ContinuousLinearMap.proj i).analyticAt _
      |>.comp (ContinuousLinearMap.snd ℂ W W |>.analyticAt _)
  apply AnalyticAt.pi (f := fun i (p : W × W) => P.diagonal p.1 p.2 i)
  intro i
  exact ((((he 0).zpow (ht 0)).mul ((he 1).zpow (ht 1))).mul ((he 2).zpow (ht 2))).mul (hf i)

end Patch
end PolarVolumes.Analytic
