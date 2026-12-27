import Wach.Node
import Wach.Adjoint
import Wach.LengthSystem
import Wach.R13_DATA_IMAGE

noncomputable section
namespace Wach
open Node
namespace Length.System
variable {K : Type*} [Field K] (S : System K)

def uJet (x y s : K) :=
    F S.A S.C S.q S.a x y*S.D' (s*x) (s*y) -
    s*x*y*(S.A*x+S.C*y)*S.B₁ (s*x) (s*y)
def vJet (x y s : K) :=
    G S.A S.C S.q S.b x y*S.D' (s*x) (s*y) -
    s*x*y*(S.A*x+S.C*y)*S.B₂ (s*x) (s*y)

theorem leading (hn : S.n=0) (x y s : K) :
    S.gu (s*x) (s*y)=s^2*S.uJet x y s ∧ S.gv (s*x) (s*y)=s^2*S.vJet x y s ∧
    S.uJet x y 0=F S.A S.C S.q S.a x y*(S.t*S.w) ∧
    S.vJet x y 0=G S.A S.C S.q S.b x y*(S.t*S.w) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [gu,N,uJet,F,hn]; ring
  · simp [gv,N,vJet,G,hn]; ring
  · simp [uJet,D',T,W]
  · simp [vJet,D',T,W]

theorem residual_iff (hn : S.n=0) (ht : S.t ≠ 0) (hw : S.w ≠ 0)
    (ha : S.a ≠ 0) (hb : S.b ≠ 0) (hq : S.q ≠ 0) (hA : S.A ≠ 0) (hC : S.C ≠ 0) :
    (∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ S.uJet x y 0=0 ∧ S.vJet x y 0=0) ↔ S.q=S.a+S.b := by
  have a (x y) := (S.leading hn x y 0).2.2.1
  have b (x y) := (S.leading hn x y 0).2.2.2
  simp only [a,b,mul_eq_zero,ht,hw,or_false]
  exact commonDirection hA hC hq ha hb
end Length.System

theorem R15_RESONANCE {K : Type*} [Field K] [CharZero K] (P : Frame K 4) (h : P.Proper) :
    (∀ i, (P.alpha i ≠ 0 ∧ P.beta i ≠ 0) ∧
      ∀ x, P.A x = P.alpha i * P.slack x i + P.beta i * P.slack x (i+2)) ∧
    (∀ q : K, ∀ b : Fin 4 → K, (∃ u, dataWeights u = (q,b)) ↔
      b 0+b 2=q ∧ b 1+b 3=q) ∧
    ((1:K) ≠ 1+1) ∧
    ∀ S : Length.System K, S.n=0 → S.t ≠ 0 → S.w ≠ 0 →
      S.a ≠ 0 → S.b ≠ 0 → S.q ≠ 0 → S.A ≠ 0 → S.C ≠ 0 →
      (∀ x y s, S.gu (s*x) (s*y)=s^2*S.uJet x y s ∧ S.gv (s*x) (s*y)=s^2*S.vJet x y s ∧
        S.uJet x y 0=F S.A S.C S.q S.a x y*(S.t*S.w) ∧
        S.vJet x y 0=G S.A S.C S.q S.b x y*(S.t*S.w)) ∧
      ((∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ S.uJet x y 0=0 ∧ S.vJet x y 0=0) ↔ S.q=S.a+S.b) :=
  ⟨fun i => ⟨P.coefficients_ne h i,fun x => P.decomposeA h.1 x i⟩,quad_image,by norm_num,
    fun S n t w a b q l r => ⟨S.leading n, S.residual_iff n t w a b q l r⟩⟩
end Wach
