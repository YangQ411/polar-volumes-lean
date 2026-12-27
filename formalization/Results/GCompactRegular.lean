import Results.FCompactRegular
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

def secondPDE (k : ℝ) (φ : Z4 → ℝ) (p : Z4 × ChartJet) : ℝ :=
  determinant (leviJet p.2.2.2) - Real.exp (φ p.1 - k * p.2.1)


lemma second_smooth {k : ℝ} {φ : Z4 → ℝ} {p : Z4 × ChartJet} (h : ContDiffAt ℝ ∞ φ p.1) :
    ContDiffAt ℝ ∞ (secondPDE k φ) p := by
  have hd : ContDiff ℝ ∞ (fun q : Z4 × ChartJet => q.2.2.2) :=
    contDiff_snd.snd.snd
  have hb (L : Lifted.Hess Z4 →L[ℝ] ℝ) := (L.contDiff.comp hd).contDiffAt (x:=p)
  exact ((((hb blocks.a).mul (hb blocks.d)).sub ((hb blocks.c).pow 2)).sub
    ((hb blocks.e).pow 2)).sub (((h.comp p contDiffAt_fst).sub
      (contDiffAt_const.mul contDiffAt_snd.fst)).exp)

lemma second_symbol {k : ℝ} {φ : Z4 → ℝ} {p : Z4 × ChartJet} (h : ContDiffAt ℝ ∞ φ p.1)
    (H : Lifted.Hess Z4) (hs : ∀ x y, H x y = H y x) :
    fderiv ℝ (secondPDE k φ) p (0,0,0,H) =
      ∑ i, ∑ j, realCofactor (leviJet p.2.2.2) i j * H (axis i) (axis j) := by
  let b : Z4 × ChartJet := (0,0,0,H)
  let l := fun t : ℝ => p + t • b
  have hl : HasDerivAt l b 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add p
  have h0 : l 0 = p := by simp [l]
  have ha := ((second_smooth (k:=k) (p:=p) h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  let c := OpenPath.mixed (leviJet p.2.2.2) (leviJet H)
  let d := determinant (leviJet H)
  have he : secondPDE k φ ∘ l = fun t => secondPDE k φ p + t * c + t^2 * d := by
    funext t
    change determinant (leviJet (p.2.2.2 + t • H)) - Real.exp (φ (p.1 + t • (0:Z4)) - k * (p.2.1 + t • (0:ℝ))) = _
    rw [detExpansion,smul_zero,add_zero,smul_zero,add_zero]
    unfold secondPDE c d
    ring
  rw [he] at ha
  rw [← cofactor_contract _ _ hs]
  have hi := hasDerivAt_id' (0:ℝ)
  exact ha.unique (by simpa only [Nat.cast_ofNat,one_mul,Nat.reduceSub,pow_one,mul_zero,zero_mul,
    add_zero,Pi.pow_apply,c] using! (((hi.mul_const c).const_add (secondPDE k φ p)).add ((hi.pow 2).mul_const d)))

variable {g φ : Z4 → ℝ} {x : Z4}

/-- Interior smoothness for the lifted elliptic determinant equation. -/
theorem second_regular {k : ℝ} (hg : ContDiffAt ℝ 2 g x)
    (hj : ∃ W ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ Jet W (1/2) M g)
    (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y)
    (he : ∀ᶠ y in 𝓝 x, determinant (Expo.complexHess g y) = Real.exp (φ y - k * g y))
    (ha : 0 < (Expo.complexHess g x).a) :
    ContDiffAt ℝ ∞ g x := by
  have hd : 0 < determinant (Expo.complexHess g x) := by rw [he.self_of_nhds];exact Real.exp_pos _
  obtain ⟨s,hs,M,hM,hj⟩ := hj
  refine local_bootstrap hs hj hM (by norm_num) (by norm_num)
    (hg.eventually (by norm_num)) (secondPDE k φ) ?_ ?_ ?_
  · have ht : Tendsto Prod.fst (𝓝 (x,chartEntries g x)) (𝓝 x) := continuous_fst.continuousAt
    filter_upwards [ht.eventually hp] with p hpp using second_smooth hpp
  · exact ⟨_,cofactor_pos ha hd,second_symbol (k:=k) (p:=(x,chartEntries g x)) hp.self_of_nhds⟩
  filter_upwards [he] with y hy using sub_eq_zero.mpr hy

#print axioms second_regular
end PolarVolumes.LocalLift.PathCompact
