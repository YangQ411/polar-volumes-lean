import Results.NormalizeSmall
import Results.NormalizeFrame
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 550000

def unit (i : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ i
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l₀ : V) (l₁ : Fin 4 → V) (l₂ : Fin 4 → Fin 4 → V)
    (b : E → M) (r : ℝ)

def family (z : ℝ × E) : V :=
  (z.1^2*r) • l₀ + ∑ i, ∑ j, ((b z.2 i j) • l₂ i j +
    (z.1 * dirD (unit i) (fun y => b y i j) z.2) • l₁ j)

lemma family_smooth (hb : smooth b 0) :
    ContDiffAt ℝ 1 (family l₀ l₁ l₂ b r) 0 := by
  have hf : ContDiffAt ℝ 1 (Prod.fst : ℝ × E → ℝ) 0 := contDiffAt_fst
  have hs : ContDiffAt ℝ 1 (Prod.snd : ℝ × E → E) 0 := contDiffAt_snd
  unfold family
  refine ContDiffAt.add ?_ ?_
  · exact ((hf.pow 2).mul contDiffAt_const).smul contDiffAt_const
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have h1 : ContDiffAt ℝ 1 (fun y => b y i j) 0 := (hb i j).of_le (by simp)
  have h2 : ContDiffAt ℝ 1 (dirD (unit i) (fun y => b y i j)) 0 :=
    ((hb i j).fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const
  change ContDiffAt ℝ 1 _ ((0 : ℝ × E).2) at h1 h2
  exact ((h1.comp 0 hs).smul contDiffAt_const).add
    ((hf.mul (h2.comp 0 hs)).smul contDiffAt_const)

lemma family_zero (hb : b 0 = 0) : family l₀ l₁ l₂ b r 0 = 0 := by
  simp [family,hb]

lemma family_small {α δ : ℝ} (hb : smooth b 0) (hz : b 0 = 0)
    (hα : 0 < α) (hl : α < 1) (hd : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      LocalBound (fun x => family l₀ l₁ l₂ b r (shrink ρ x)) α δ :=
  local_small (family_smooth l₀ l₁ l₂ b r hb) (family_zero l₀ l₁ l₂ b r hz) hα hl hd

lemma family_clm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e₀ : W →L[ℝ] ℝ) (e₁ : Fin 4 → W →L[ℝ] ℝ) (e₂ : Fin 4 → Fin 4 → W →L[ℝ] ℝ)
    {α δ : ℝ} (hb : smooth b 0) (hz : b 0 = 0)
    (hα : 0 < α) (hl : α < 1) (hd : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      LocalCoeff (fun x => family e₀ e₁ e₂ b r (shrink ρ x)) α δ :=
  family_small e₀ e₁ e₂ b r hb hz hα hl hd
def compose {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e₀ : W →L[ℝ] ℝ) (e₁ : Fin 4 → W →L[ℝ] ℝ) (e₂ : Fin 4 → Fin 4 → W →L[ℝ] ℝ)
    (z : ℝ × E) : W →L[ℝ] ℝ := family e₀ e₁ e₂ b r z

lemma compose_apply {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e₀ : W →L[ℝ] ℝ) (e₁ : Fin 4 → W →L[ℝ] ℝ) (e₂ : Fin 4 → Fin 4 → W →L[ℝ] ℝ)
    (z : ℝ × E) (w : W) : compose b r e₀ e₁ e₂ z w =
      z.1^2*r*e₀ w + ∑ i, ∑ j, (b z.2 i j * e₂ i j w +
        z.1 * dirD (unit i) (fun y => b y i j) z.2 * e₁ j w) := by
  simp only [compose,family,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,smul_eq_mul]

#print axioms family_clm
end PolarVolumes.Schauder.Newton.Affine
