import Results.HomogeneousJacobian
import Results.HomogeneousForm
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1500000

variable {V : Set Z} {f g : Z → ℝ} {u v : ℕ → Z → ℝ}

def RepLimit (V : Set Z) (u : ℕ → Z → ℝ) (f : Z → ℝ) : Prop :=
  ∃ (m : ℕ → Scalar V) (x : Scalar V), (∀ n, ⇑(m n) =ᵐ[volume.restrict V] u n) ∧
    (⇑x =ᵐ[volume.restrict V] f) ∧ Tendsto m atTop (𝓝 x)

theorem RepLimit.sub (hu : RepLimit V u f) (hv : RepLimit V v g) :
    RepLimit V (fun n z => u n z - v n z) (fun z => f z - g z) := by
  obtain ⟨m,x,hm,hx,ht⟩ := hu
  obtain ⟨d,y,hd,hy,hs⟩ := hv
  exact ⟨fun n => m n - d n,x-y,fun n =>
    (Lp.coeFn_sub _ _).trans ((hm n).sub (hd n)),(Lp.coeFn_sub _ _).trans (hx.sub hy),ht.sub hs⟩

theorem RepLimit.add (hu : RepLimit V u f) (hv : RepLimit V v g) :
    RepLimit V (fun n z => u n z + v n z) (fun z => f z + g z) := by
  obtain ⟨m,x,hm,hx,ht⟩ := hu
  obtain ⟨d,y,hd,hy,hs⟩ := hv
  exact ⟨fun n => m n + d n,x+y,fun n =>
    (Lp.coeFn_add _ _).trans ((hm n).add (hd n)),(Lp.coeFn_add _ _).trans (hx.add hy),ht.add hs⟩

theorem RepLimit.times (hu : RepLimit V u f) (ho : IsOpen V)
    {c : Z → ℝ} (hc : Continuous c) {M : ℝ} (hm : ∀ z, |c z| ≤ M) :
    RepLimit V (fun n z => c z * u n z) (fun z => c z * f z) := by
  obtain ⟨m,x,h,hx,ht⟩ := hu
  obtain ⟨T,hT⟩ := multiplier ho c hc.continuousOn (fun z _ => hm z)
  refine ⟨fun n => T (m n), T x,?_,?_,T.continuous.continuousAt.tendsto.comp ht⟩
  · intro n
    filter_upwards [hT (m n),h n] with z he hz
    rw [he,hz]
  filter_upwards [hT x,hx] with z he hz
  rw [he,hz]

theorem RepLimit.sum {U : Idx → ℕ → Z → ℝ} {F : Idx → Z → ℝ}
    (hu : ∀ i, RepLimit V (U i) (F i)) (s : Finset Idx) :
    RepLimit V (fun n z => ∑ i ∈ s, U i n z) (fun z => ∑ i ∈ s, F i z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0,0,fun _ => Lp.coeFn_zero _ _ _,Lp.coeFn_zero _ _ _,tendsto_const_nhds⟩
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (hu i).add ih

def LiftBound (V : Set Z) (T : Z → Z) : Prop :=
  ∀ g : Z → ℝ, StronglyMeasurable g → MemLp g 2 (volume.restrict V) →
    MemLp (fun z => g (T z)) 2 (volume.restrict V) ∧
    (∫ z in V, (g (T z))^2) ≤ 2 * ∫ z in V, (g z)^2

theorem RepLimit.pull {T : Z → Z} (hu : RepLimit V u f) (hT : LiftBound V T)
    (hm : ∀ n, StronglyMeasurable (u n)) (hf : StronglyMeasurable f) :
    RepLimit V (fun n z => u n (T z)) (fun z => f (T z)) := by
  obtain ⟨m,x,h,hx,ht⟩ := hu
  have hu' (n : ℕ) := (Lp.memLp (m n)).ae_eq (h n)
  have hf' := (Lp.memLp x).ae_eq hx
  have hp (n : ℕ) := (hT (u n) (hm n) (hu' n)).1
  have hq := (hT f hf hf').1
  let a := fun n => (hp n).toLp _
  let b := hq.toLp _
  refine ⟨a,b,fun n => (hp n).coeFn_toLp,hq.coeFn_toLp,?_⟩
  have hle (n : ℕ) : ‖a n - b‖^2 ≤ 2 * ‖m n - x‖^2 := by
    rw [norm_sq _ ((Lp.coeFn_sub _ _).trans (((hp n).coeFn_toLp).sub hq.coeFn_toLp)),
      norm_sq _ ((Lp.coeFn_sub _ _).trans ((h n).sub hx))]
    exact (hT (u n - f) ((hm n).sub hf) ((hu' n).sub hf')).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hz : Tendsto (fun n => 2 * ‖m n - x‖ ^ 2) atTop (𝓝 (0:ℝ)) := by
    simpa using (((ht.sub (tendsto_const_nhds (x:=x))).norm.pow 2).const_mul (2:ℝ))
  filter_upwards [hz.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε^2))] with n hn
  rw [dist_eq_norm]
  nlinarith only [(hle n).trans_lt hn,hε]

#print axioms RepLimit.pull

end PolarVolumes.LocalLift.Sobolev.Dirichlet
