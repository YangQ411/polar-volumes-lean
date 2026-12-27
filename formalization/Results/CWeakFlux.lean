import Results.CWeakPair
import Results.NormalizeSolve
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 180000

variable {V D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E}

variable {v : E → ℝ} {α N : ℝ} {b : E → M} {x : E}
def eco (b : E → M) (ρ : ℝ) (i j : Fin 4) (y : E) := b (ρ • y) i j
def eflux (b : E → M) (ρ : ℝ) (v : E → ℝ) (i : Fin 4) (y : E) :=
  dirD (unit i) v y + ∑ j, eco b ρ i j y * dirD (unit j) v y

theorem eco_deriv (hb : smooth b (ρ • x)) (i j : Fin 4) :
    DifferentiableAt ℝ (eco b ρ i j) x ∧
    dirD (unit i) (eco b ρ i j) x = ρ * dirD (unit i) (fun y => b y i j) (ρ • x) := by
  have hd : HasFDerivAt (fun y : E => ρ • y) (ρ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul ρ
  have he := ((hb i j).differentiableAt (by simp)).hasFDerivAt.comp x hd
  refine ⟨he.differentiableAt,?_⟩
  change fderiv ℝ ((fun y => b y i j) ∘ (fun y : E => ρ • y)) x (unit i) = _
  rw [he.fderiv]
  simp [dirD]

theorem eflux_deriv (hv : Jet univ α N v) (hb : smooth b (ρ • x)) (i : Fin 4) :
    DifferentiableAt ℝ (eflux b ρ v i) x ∧
    dirD (unit i) (eflux b ρ v i) x =
      dirD (unit i) (dirD (unit i) v) x +
      ∑ j, (b (ρ • x) i j * fderiv ℝ (fderiv ℝ v) x (unit i) (unit j) +
        ρ * dirD (unit i) (fun y => b y i j) (ρ • x) * dirD (unit j) v x) := by
  have hd (j) : DifferentiableAt ℝ (dirD (unit j) v) x :=
    (hv.1 x trivial).2.1.clm_apply (differentiableAt_const _)
  have hj (j) : DifferentiableAt ℝ (fun y => eco b ρ i j y * dirD (unit j) v y) x := (eco_deriv hb i j).1.mul (hd j)
  have ht := DifferentiableAt.fun_sum (u:=Finset.univ) (fun j _ => hj j)
  refine ⟨(hd i).add ht,?_⟩
  unfold eflux
  change fderiv ℝ _ x (unit i) = _
  rw [fderiv_fun_add (hd i) ht,fderiv_fun_sum (fun j _ => hj j),add_apply,sum_apply]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [fderiv_fun_mul (eco_deriv hb i j).1 (hd j)]
  have h1 := (eco_deriv hb i j).2
  unfold dirD at h1
  simp only [smul_apply,smul_eq_mul,add_apply,h1]
  unfold dirD
  rw [fderiv_clm_apply (hv.1 x trivial).2.1 (differentiableAt_const (unit j))]
  simp [eco,mul_comm]

theorem eflux_eq (hv : Jet univ α N v) (x₀ : E) (S : M) (ρ : ℝ) (a : Z → Block) (i : Fin 4) :
    Sobolev.flux (scaled a x₀ S ρ) (v ∘ fourEquiv) (index i) =
    eflux (adjusted (transfer a) x₀ S) ρ v i ∘ fourEquiv := by
  funext z
  simp only [Sobolev.flux,mulVec,dotProduct]
  rw [← Equiv.sum_comp index]
  simp only [scaled,Matrix.submatrix_apply,index.symm_apply_apply,Matrix.add_apply,
    transfer_gradient (hv.1 (fourEquiv z) trivial).1,add_mul,Finset.sum_add_distrib]
  simp [Matrix.one_apply,eflux,eco]

#print axioms eflux_eq
#print axioms eflux_deriv
end PolarVolumes.Schauder.Newton.Affine