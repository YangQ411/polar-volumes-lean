import Wach.R15_IMAGE
import Wach.R13_LIKELIHOOD

noncomputable section
namespace Wach
open Table
variable {K : Type*} [Field K]

namespace Table

/-- Two log-ratio derivatives on the quadric modulo the radial direction. -/
def contrast (p v : Cells K) : Pt K :=
  (v 0/p 0-v 1/p 1,v 0/p 0-v 3/p 3)

theorem equal_contrast {p v w : Cells K} {l : K}
    (hp : openPoint l p) (hv : tangent l p v) (hw : tangent l p w)
    (hc : contrast p v = contrast p w) :
    ∀ i, v i/p i = w i/p i + (v 0/p 0-w 0/p 0) := by
  have h₁ := congrArg Prod.fst hc
  have h₃ := congrArg Prod.snd hc
  simp only [contrast] at h₁ h₃
  have lv := (logTangent hp v).mp hv
  have lw := (logTangent hp w).mp hw
  intro i
  fin_cases i
  · simp
  · change v 1/p 1 = w 1/p 1 + _
    linear_combination -h₁
  · change v 2/p 2 = w 2/p 2 + _
    linear_combination lv - lw - h₁ - h₃
  · change v 3/p 3 = w 3/p 3 + _
    linear_combination -h₃

theorem radial {p v w : Cells K} {l : K}
    (hp : openPoint l p) (hv : tangent l p v) (hw : tangent l p w)
    (hc : contrast p v = contrast p w) :
    total v = total w + (v 0/p 0-w 0/p 0) := by
  have e (i) : v i = w i + (v 0/p 0-w 0/p 0)*p i := by
    have e := congrArg (· * p i) (equal_contrast hp hv hw hc i)
    simpa [add_mul,div_mul_cancel₀ _ (hp.2.2 i)] using e
  calc
    total v = ∑ i, (w i + (v 0/p 0-w 0/p 0)*p i) := Finset.sum_congr rfl fun i _ => e i
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,show ∑ i, p i = 1 from hp.2.1,mul_one]
      rfl

theorem score_contrast {p v w : Cells K} {l : K}
    (hp : openPoint l p) (hv : tangent l p v) (hw : tangent l p w)
    (hc : contrast p v = contrast p w) (u : Cells K) :
    homogeneousScore u p v = homogeneousScore u p w := by
  have e : score u p v = score u p w + total u * (v 0/p 0-w 0/p 0) := by
    unfold score total
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [equal_contrast hp hv hw hc i,mul_add]
  unfold homogeneousScore
  rw [e,radial hp hv hw hc,hp.2.1,div_one,div_one]
  ring

end Table
namespace Frame
variable (P : Frame K 4)

theorem log_dp (h : P.Proper) (x : Pt K) (hx : P.Valid x) (d : Pt K) (i : Fin 4) :
    P.dp x d i / P.prob x i =
      total (P.dg x d) - P.dg x d i - P.dg x d (i+1) - P.dA x d / P.A x := by
  rw [← P.dlog_Ai (by decide) h.2.2.1 x d hx i, P.dA_sum]
  have hi := P.Ai_ne h.2.2.1 hx i
  have ha := hx.2
  unfold dp normalizedDot quotientDot prob
  change (P.dAi x d i * P.A x - P.Ai x i * total (P.dAi x d)) / P.A x ^ 2 /
    (P.Ai x i / P.A x) = _
  field_simp

theorem dp_tangent (h : P.Proper) (x : Pt K) (hx : P.Valid x) (d : Pt K) :
    tangent P.ratio (P.prob x) (P.dp x d) := by
  apply (logTangent (P.containment h.2.2.1 hx) _).mpr
  simp only [P.log_dp h x hx d,show (0:Fin 4)+1=1 by decide,
    show (1:Fin 4)+1=2 by decide, show (2:Fin 4)+1=3 by decide,show (3:Fin 4)+1=0 by decide]
  ring

def logRatioMap (x : Pt K) : Pt K →ₗ[K] Pt K where
  toFun d := (P.dg x d 2-P.dg x d 0,P.dg x d 3-P.dg x d 1)
  map_add' a b := by ext <;> simp [dg,dot] <;> ring
  map_smul' a b := by ext <;> simp [dg,dot] <;> ring

theorem contrast_map (h : P.Proper) (x : Pt K) (hx : P.Valid x) (d : Pt K) :
    contrast (P.prob x) (P.dp x d) = P.logRatioMap x d := by
  simp [contrast,P.log_dp h x hx d,logRatioMap,show (3:Fin 4)+1=0 by decide]
  constructor <;> ring

theorem logRatioSurjective (h : P.Proper) (x : Pt K) (hx : P.Valid x) :
    Function.Surjective (P.logRatioMap x) := by
  apply LinearMap.surjective_of_injective
  intro d e he
  rw [← P.contrast_map h x hx d,← P.contrast_map h x hx e] at he
  have hp := P.containment h.2.2.1 hx
  have hd := P.dp_tangent h x hx d
  have hg := P.dp_tangent h x hx e
  have hz := radial hp hd hg he
  rw [show total (P.dp x d) = 0 from normalizedDot_sum _ _,
      show total (P.dp x e) = 0 from normalizedDot_sum _ _,zero_add] at hz
  have eq : P.dp x d = P.dp x e := by
    funext i
    have hq := equal_contrast hp hd hg he i
    rw [← hz,add_zero] at hq
    exact (div_left_inj₀ (hp.2.2 i)).mp hq
  exact (P.differential_precision (by decide) h.1 x d hx.2).symm.trans
    ((congrArg P.bary eq).trans (P.differential_precision (by decide) h.1 x e hx.2))

theorem data_iff (h : P.Proper) (u : Cells K) (x : Pt K) (hx : P.Valid x) :
    (∀ d, P.weighted (dataWeights u) x d = 0) ↔ Table.crit P.ratio u (P.prob x) := by
  have hp := P.containment h.2.2.1 hx
  have pull (d : Pt K) :
      homogeneousScore u (P.prob x) (P.dp x d) = P.weighted (dataWeights u) x d := by
    rw [homogeneousScore,show total (P.dp x d) = 0 from normalizedDot_sum _ _,
      zero_div,mul_zero,sub_zero,P.pullback (by decide) h.2.2.1 u x d hx]
  constructor
  · intro e v hv
    obtain ⟨d,hd⟩ := P.logRatioSurjective h x hx (contrast (P.prob x) v)
    have hc := (P.contrast_map h x hx d).trans hd
    rw [score_contrast hp hv (P.dp_tangent h x hx d) hc.symm u,pull,e]
  · intro e d
    rw [← pull]
    exact e _ (P.dp_tangent h x hx d)

end Frame
end Wach