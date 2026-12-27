import Geo.Extend

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff

namespace Geo.Extend
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

abbrev torModel := (𝓡 1).prod tmodel
abbrev freeModel := torModel.prod 𝓘(ℝ,E 3)
abbrev sideModel := tmodel.prod 𝓘(ℝ,E 2 × ℂ)

def S0 : T ≃* P6.Tor × Unit where
  toFun g := ((g 0,g 1,g 2),())
  invFun z := ![z.1.1,z.1.2.1,z.1.2.2]
  left_inv g := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def pair : T2 ≃* K2 where
  toFun g := (g 0,g 1)
  invFun z := ![z.1,z.2]
  left_inv g := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {H : Subgroup T} {S : Submodule ℝ (E 3)} (B : SideSplit H S)
def S1 : T ≃* K2 × Circle where
  toFun g := (pair (B.Q.symm g).2,(B.Q.symm g).1)
  invFun z := B.Q (z.2,pair.symm z.1)
  left_inv g := by simp
  right_inv _ := by simp
  map_mul' _ _ := by simp

theorem side_fst (g : T) : (S1 B g).1 = 1 ↔ g ∈ H := by
  obtain ⟨⟨t,x⟩,rfl⟩ := B.Q.surjective g
  change pair (B.Q.symm (B.Q (t,x))).2 = 1 ↔ _
  rw [B.Q.symm_apply_apply,B.inStabilizer]
  exact pair.injective.eq_iff' (map_one pair)

theorem side_snd (k : Circle) : (S1 B).symm (1,k) = (B.e.symm k).val := by
  change B.Q (k,pair.symm 1) = _
  rw [map_one,B.circle_eq]

theorem smooth_scalar (c : ℝ) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ => Circle.exp (t*c)) :=
  contMDiff_circleExp.comp ((contDiff_id.mul contDiff_const).contMDiff)

theorem free_paths (x : E 3) :
    ∃ path : ℝ → P6.Tor, ContMDiff 𝓘(ℝ,ℝ) torModel ∞ path ∧
      path 0 = 1 ∧ ∀ t, S0.symm (path t,1) = P2B.orbit x t := by
  refine ⟨fun t => (Circle.exp (t*x 0),Circle.exp (t*x 1),Circle.exp (t*x 2)),
    (smooth_scalar _).prodMk ((smooth_scalar _).prodMk (smooth_scalar _)),?_,?_⟩
  · simp
  · intro t; funext i; fin_cases i <;> rfl

theorem side_paths (x : E 2) :
    ∃ path : ℝ → K2, ContMDiff 𝓘(ℝ,ℝ) tmodel ∞ path ∧
      path 0 = 1 ∧ ∀ t, (S1 B).symm (path t,1) = P2B.orbit (B.A (0,x)) t := by
  refine ⟨fun t => pair (expV (t • x)),(smooth_scalar _).prodMk (smooth_scalar _),?_,?_⟩
  · simp [expV_zero]
  · intro t
    change B.Q (1,pair.symm (pair (expV (t • x)))) = expV (t • B.A (0,x))
    rw [pair.symm_apply_apply,← map_smul,Prod.smul_mk,smul_zero,← B.exp_eq,Circle.exp_zero]

variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X]

theorem side_motion (hs : Smooth2 X V) :
    ContMDiff (tmodel.prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun z : K2 × X => (S1 B).symm (z.1,1) • z.2) := by
  let f := (S1 B).symm.toMonoidHom.comp (MonoidHom.inl K2 Circle)
  apply hs f
  have hp : Continuous pair.symm := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact B.Q.continuous.comp (continuous_const.prodMk hp)

theorem free_motion (hs : Smooth2 X V) :
    ContMDiff (torModel.prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun z : P6.Tor × X => S0.symm (z.1,1) • z.2) := by
  let f := MonoidHom.mk' (fun k : K2 => (![k.1,1,1] : T))
    (by intro u v; funext i; fin_cases i <;> simp)
  let g := MonoidHom.mk' (fun k : K2 => (![1,k.1,k.2] : T))
    (by intro u v; funext i; fin_cases i <;> simp)
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_const
  have cg : Continuous g := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_snd
  have eq (k : P6.Tor) : S0.symm (k,1) = f (k.1,1) * g k.2 := by
    change ![k.1,k.2.1,k.2.2] = (![k.1,1,1] : T) * ![1,k.2.1,k.2.2]
    funext i; fin_cases i <;> simp
  simp_rw [eq,mul_smul]
  apply (hs f cf).comp (f := fun z : P6.Tor × X => ((z.1.1,1),g z.1.2 • z.2))
  exact ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_const).prodMk
    ((hs g cg).comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))

end Geo.Extend
