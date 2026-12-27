import Results.FCompactCofactor
import Results.FCompactGeneral
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000


open OpenPath
attribute [local instance high] ChartNorm.chartGroup ChartNorm.chartSpace
  ChartNorm.chartPairGroup ChartNorm.chartPairSpace

def detPDE (φ : Z4 → ℝ) (p : Z4 × ChartJet) : ℝ :=
  determinant (leviJet p.2.2.2) - φ p.1

def blocks := wirtinger (axis (0,0)) (axis (0,1)) (axis (1,0)) (axis (1,1))

lemma det_smooth {φ : Z4 → ℝ} {p : Z4 × ChartJet} (h : ContDiffAt ℝ ∞ φ p.1) :
    ContDiffAt ℝ ∞ (detPDE φ) p := by
  have hd : ContDiff ℝ ∞ (fun q : Z4 × ChartJet => q.2.2.2) :=
    contDiff_snd.snd.snd
  have hb (L : Lifted.Hess Z4 →L[ℝ] ℝ) := (L.contDiff.comp hd).contDiffAt (x:=p)
  exact ((((hb blocks.a).mul (hb blocks.d)).sub ((hb blocks.c).pow 2)).sub
    ((hb blocks.e).pow 2)).sub (h.comp p contDiffAt_fst)

lemma detExpansion (H K : Lifted.Hess Z4) (t : ℝ) :
    determinant (leviJet (H + t • K)) = determinant (leviJet H) +
      t * OpenPath.mixed (leviJet H) (leviJet K) + t^2 * determinant (leviJet K) := by
  have he (L : Lifted.Hess Z4 →L[ℝ] ℝ) : L (H + t • K) = L H + t * L K := by
    rw [map_add,map_smul,smul_eq_mul]
  simp only [determinant,OpenPath.mixed]
  rw [show (leviJet (H + t • K)).a = (leviJet H).a + t * (leviJet K).a from he blocks.a,
    show (leviJet (H + t • K)).d = (leviJet H).d + t * (leviJet K).d from he blocks.d,
    show (leviJet (H + t • K)).c = (leviJet H).c + t * (leviJet K).c from he blocks.c,
    show (leviJet (H + t • K)).e = (leviJet H).e + t * (leviJet K).e from he blocks.e]
  ring

lemma det_symbol {φ : Z4 → ℝ} {p : Z4 × ChartJet} (h : ContDiffAt ℝ ∞ φ p.1)
    (H : Lifted.Hess Z4) (hs : ∀ x y, H x y = H y x) :
    fderiv ℝ (detPDE φ) p (0,0,0,H) =
      ∑ i, ∑ j, realCofactor (leviJet p.2.2.2) i j * H (axis i) (axis j) := by
  let b : Z4 × ChartJet := (0,0,0,H)
  let l := fun t : ℝ => p + t • b
  have hl : HasDerivAt l b 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add p
  have h0 : l 0 = p := by simp [l]
  have ha := ((det_smooth (p:=p) h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  let c := OpenPath.mixed (leviJet p.2.2.2) (leviJet H)
  let d := determinant (leviJet H)
  have he : detPDE φ ∘ l = fun t => detPDE φ p + t * c + t^2 * d := by
    funext t
    change determinant (leviJet (p.2.2.2 + t • H)) - φ (p.1 + t • (0:Z4)) = _
    rw [detExpansion,smul_zero,add_zero]
    unfold detPDE c d
    ring
  rw [he] at ha
  rw [← cofactor_contract _ _ hs]
  have hi := hasDerivAt_id' (0:ℝ)
  exact ha.unique (by simpa only [Nat.cast_ofNat,one_mul,Nat.reduceSub,pow_one,mul_zero,zero_mul,
    add_zero,Pi.pow_apply,c] using! (((hi.mul_const c).const_add (detPDE φ p)).add ((hi.pow 2).mul_const d)))

#print axioms det_symbol
end PolarVolumes.LocalLift.PathCompact
