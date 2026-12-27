import Results.CWeakMass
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

variable {u : ℕ → Z → ℝ} {f : Z → ℝ} {g : Idx → Z → ℝ}

lemma F_limit (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V)
    (hi : MapsTo (F x₀ S ρ) V D) (hu : RepLimit D u f)
    (hm : ∀ n, StronglyMeasurable (u n)) (hf : StronglyMeasurable f) :
    RepLimit V (fun n => u n ∘ F x₀ S ρ) (f ∘ F x₀ S ρ) := by
  obtain ⟨m,x,h,hx,ht⟩ := hu
  have hu' (n : ℕ) := (Lp.memLp (m n)).ae_eq (h n)
  have hf' := (Lp.memLp x).ae_eq hx
  have hp (n : ℕ) := (F_L2 hs hρ ho hi (hm n) (hu' n)).1
  have hq := (F_L2 hs hρ ho hi hf hf').1
  let b := hq.toLp _
  let c := fun n => (hp n).toLp _
  refine ⟨c,b,fun n => (hp n).coeFn_toLp,hq.coeFn_toLp,?_⟩
  have hle (n : ℕ) : ‖c n - b‖^2 ≤ (ρ^4*S.det)⁻¹ * ‖m n - x‖^2 := by
    rw [norm_sq _ ((Lp.coeFn_sub _ _).trans (((hp n).coeFn_toLp).sub hq.coeFn_toLp)),
      norm_sq _ ((Lp.coeFn_sub _ _).trans ((h n).sub hx))]
    exact (F_L2 hs hρ ho hi ((hm n).sub hf) ((hu' n).sub hf')).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz : Tendsto (fun n => (ρ^4*S.det)⁻¹ * ‖m n - x‖ ^ 2) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (((ht.sub (tendsto_const_nhds (x:=x))).norm.pow 2).const_mul (ρ^4*S.det)⁻¹)
  filter_upwards [hz.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε^2))] with n hn
  rw [dist_eq_norm]
  nlinarith only [(hle n).trans_lt hn,hε]

def FG (x₀ : E) (S : M) (ρ : ℝ) (g : Idx → Z → ℝ) (i : Idx) (z : Z) :=
  changeGrad S ρ (fun j => g j (F x₀ S ρ z)) i

theorem F_jet (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V)
    (hi : MapsTo (F x₀ S ρ) V D) (hu : ApproxJet D u f g) :
    ApproxJet V (fun n => u n ∘ F x₀ S ρ) (f ∘ F x₀ S ρ) (FG x₀ S ρ g) := by
  have hc := F_smooth x₀ S ρ
  refine ⟨fun n => (hu.smooth n).comp hc, hu.meas.comp_measurable hc.continuous.measurable,?_,
    F_limit hs hρ ho hi hu.mass (fun n => (hu.smooth n).continuous.stronglyMeasurable)
      hu.meas,?_⟩
  · intro i
    unfold FG changeGrad
    apply Finset.stronglyMeasurable_fun_sum
    exact fun j _ => stronglyMeasurable_const.mul
      ((hu.gradMeas j).comp_measurable hc.continuous.measurable)
  intro i
  have hd (n : ℕ) (z : Z) := F_grad (x₀:=x₀) (S:=S) (ρ:=ρ) (z:=z)
    ((hu.smooth n).differentiable (by simp) _)
  simp_rw [hd]
  have h (j : Idx) := F_limit hs hρ ho hi (hu.grad j)
    (fun n => (((hu.smooth n).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiff_const (c:=axis j))).continuous.stronglyMeasurable) (hu.gradMeas j)
  exact RepLimit.sum (fun j => (h j).times ho
    (continuous_const (y:=ρ*S (index.symm j) (index.symm i)))
    (M:=|ρ*S (index.symm j) (index.symm i)|) (fun _ => le_rfl)) Finset.univ

structure Represents (w : Ambient V) (f : Z → ℝ) (g : Idx → Z → ℝ) : Prop where
  mass : ⇑(w none) =ᵐ[volume.restrict V] f
  grad : ∀ i, ⇑(w (some i)) =ᵐ[volume.restrict V] g i

theorem realize (ho : IsOpen V) (hu : ApproxJet V u f g) :
    ∃ w : Ambient V, Represents w f g ∧ WeakFirst (w none) (fun i => w (some i)) := by
  obtain ⟨m,x,h,hx,ht⟩ := hu.mass
  choose d y hd hy hs using (show ∀ i, ∃ (d : ℕ → Scalar V) (y : Scalar V),
    (∀ n, ⇑(d n) =ᵐ[volume.restrict V] fun z => realGrad (u n) z i) ∧
    (⇑y =ᵐ[volume.restrict V] g i) ∧ Tendsto d atTop (𝓝 y) from hu.grad)
  let w : Ambient V := WithLp.toLp 2 (fun | none => x | some i => y i)
  exact ⟨w,⟨hx,hy⟩,weak_first ho hu.smooth ht h hs hd⟩

#print axioms realize
#print axioms F_jet
end PolarVolumes.Schauder.Newton.Affine