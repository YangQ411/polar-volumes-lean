import Results.PathRatio

noncomputable section
namespace PolarVolumes.Transverse.Input
open Area ConeHessian Sublevel Set MeasureTheory Filter Topology

variable {K : Set Plane} {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane} {P τ c : ℝ}

lemma density_bound (B : Primal K f₀ p₀) (hp : ∀ x, |ricci f₀ p₀ x| ≤ P) (x : Plane) :
    Real.exp (-P) * jacobian p₀ x ≤ 9 * density f₀ x ∧
    9 * density f₀ x ≤ Real.exp P * jacobian p₀ x := by
  have h : 0 < 9 * density f₀ x / jacobian p₀ x :=
    div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (B.det_pos x)
  rw [← le_div_iff₀ (B.det_pos _),← div_le_iff₀ (B.det_pos _),
    ← Real.le_log_iff_exp_le h,← Real.log_le_iff_le_exp h]
  exact abs_le.mp (hp x)

theorem density_mass (T : Target K) (B : Primal K f₀ p₀) (hp : ∀ x, |ricci f₀ p₀ x| ≤ P) :
    Integrable (fun x => 9 * density f₀ x) ∧ 0 < ∫ x, 9 * density f₀ x := by
  have h₀ := (B.mass T).1
  have hc : Continuous (fun x => 9 * density f₀ x) := by
    have h := B.diff.continuous
    unfold density
    fun_prop
  have hi : Integrable (fun x => 9 * density f₀ x) := by
    refine (h₀.const_mul (Real.exp P)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < 9*density f₀ x from mul_pos (by norm_num) (Real.exp_pos _))]
    exact (density_bound B hp x).2
  refine ⟨hi,lt_of_lt_of_le ?_ (integral_mono (h₀.const_mul (Real.exp (-P))) hi
    (fun x => (density_bound B hp x).1))⟩
  rw [integral_const_mul,(B.mass T).2]
  exact mul_pos (Real.exp_pos _) T.balanced.1

def ReferenceMass (K : Set Plane) (f₀ : Plane → ℝ) :=
  (∫ x, 9 * density f₀ x) = volume.real K

theorem normalize (T : Target K) (B : Primal K f₀ p₀) (hp : ∀ x, |ricci f₀ p₀ x| ≤ P) :
    ∃ b : ℝ, let g := fun x => f₀ x - b
             Primal K g p₀ ∧ ReferenceMass K g ∧ ∀ x, |ricci g p₀ x| ≤ P + |3*b| := by
  obtain ⟨_,hn⟩ := density_mass T B hp
  let N := ∫ x, 9 * density f₀ x
  let b := Real.log (volume.real K / N) / 3
  let g := fun x => f₀ x - b
  have he (x : Plane) : 9 * density g x = Real.exp (3*b) * (9 * density f₀ x) := by
    rw [density,density,show -3*g x = 3*b + -3*f₀ x by unfold g; ring,Real.exp_add]
    ring
  refine ⟨b,B.shift b,?_,?_⟩
  · change (∫ x, 9 * density g x) = _
    simp_rw [he]
    rw [integral_const_mul,show 3 * b = Real.log (volume.real K / N) by unfold b; ring,
      Real.exp_log (show 0 < volume.real K / N from div_pos T.balanced.1 hn)]
    exact div_mul_cancel₀ _ hn.ne'
  · intro x
    change |Real.log (9 * density g x / jacobian p₀ x)| ≤ _
    rw [he,density,mul_div_assoc,Real.log_mul (Real.exp_pos _).ne'
      (div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (B.det_pos _)).ne',Real.log_exp,
      add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hp x) le_rfl)

theorem first_scalar (T : Target K) (A : Primal K f p) (B : Primal K f₀ p₀)
    (he : First f₀ p p₀ τ c) :
    c = Real.log (volume.real K / (∫ x, Real.exp (τ * ricci f₀ p₀ x) * jacobian p₀ x)) := by
  have hj (x : Plane) : Real.exp (τ * ricci f₀ p₀ x) * jacobian p₀ x =
      Real.exp (-c) * jacobian p x := by
    have d := congrArg Real.exp (he x)
    rw [Real.exp_log (div_pos (A.det_pos _) (B.det_pos _)),Real.exp_add] at d
    rw [(div_eq_iff (B.det_pos x).ne').mp d,Real.exp_neg]
    field_simp
  simp_rw [hj]
  have hp : 0 < volume.real K := T.balanced.1
  rw [integral_const_mul,(A.mass T).2,Real.exp_neg,
    show volume.real K / ((Real.exp c)⁻¹ * volume.real K) = Real.exp c by field_simp,Real.log_exp]

theorem first_end (T : Target K) (A : Primal K f p) (B : Primal K f₀ p₀)
    (h : ReferenceMass K f₀) (he : First f₀ p p₀ 1 c) : c = 0 ∧ Equation f f₀ p p₀ 0 0 := by
  have hj (x : Plane) : Real.exp (1 * ricci f₀ p₀ x) * jacobian p₀ x = 9 * density f₀ x := by
    rw [one_mul,ricci,Real.exp_log (div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (B.det_pos _)),
      div_mul_cancel₀ _ (B.det_pos x).ne']
    rfl
  have h₀ := first_scalar T A B he
  simp_rw [hj] at h₀
  rw [show (∫ x, 9 * density f₀ x) = volume.real K from h, div_self (show 0 < volume.real K from T.balanced.1).ne',
    Real.log_one] at h₀
  exact ⟨h₀,fun x => by simp [he x,h₀,ricci]⟩

theorem first_start (B : Primal K f₀ p₀) :
    First f₀ p₀ p₀ 0 0 ∧ Normalized f₀ f₀ p₀ :=
  ⟨fun x => by simp [(B.det_pos x).ne'],by simp [Normalized]⟩

/-- A single integrable envelope for the third moments on the entire first path. -/
theorem moment_envelope (T : Target K) (B : Primal K f₀ p₀)
    (hp : ∀ x, |ricci f₀ p₀ x| ≤ P) :
    ∃ E : Plane → ℝ, Integrable E ∧
      ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
        t ∈ Icc (0:ℝ) 1 → Primal K f p → First f₀ p p₀ t c →
        ∀ x, jacobian p x * ‖x‖^3 ≤ E x := by
  obtain ⟨δ,hδ,C,_,href⟩ := reference_growth B.growth T.inside
  let L := 2 * Real.exp (C/2) / δ
  have hl : 0 < L := by unfold L; positivity
  let a := Real.exp (2*P) * Real.exp P
  have ha : 0 < a := by unfold a; positivity
  have hi := ((density_mass T B hp).1.comp_add_right ((1/2:ℝ) • (0:Plane))).comp_smul
    (by norm_num : (1/2:ℝ) ≠ 0)
  refine ⟨fun x => (a * L^3) * (9 * density f₀ (mid 0 x)),hi.const_mul _,?_⟩
  intro t c f p ht A he x
  have r := (first_ratio T B hp t c f p ht A he).2 x
  have d := (density_bound B hp x).1
  have dj : jacobian p₀ x ≤ Real.exp P * (9 * density f₀ x) := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at d
    exact d
  have up : jacobian p x ≤ a * (9 * density f₀ x) := by
    unfold a
    rw [mul_assoc]
    exact ((div_le_iff₀ (B.det_pos x)).mp r.2).trans
      (mul_le_mul_of_nonneg_left dj (Real.exp_pos _).le)
  have n : ‖x‖ ≤ L * Real.exp ((f₀ x - f₀ 0)/2) := by
    unfold L
    rw [div_mul_eq_mul_div,mul_assoc,← Real.exp_add,le_div_iff₀ hδ]
    linarith [href x,Real.add_one_le_exp (C/2+(f₀ x-f₀ 0)/2)]
  calc
    _ ≤ (a * (9 * density f₀ x)) * (L * Real.exp ((f₀ x-f₀ 0)/2))^3 :=
      mul_le_mul up (pow_le_pow_left₀ (norm_nonneg _) n _) (by positivity)
        ((A.det_pos x).le.trans up)
    _ = (a * L^3) * (9 * (Real.exp ((f₀ x-f₀ 0)/2)^3 * density f₀ x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (envelope_density B.strict.convexOn 0 x) (by norm_num)) (by positivity)

theorem first_uniform (T : Target K) (B : Primal K f₀ p₀)
    (hp : ∀ x, |ricci f₀ p₀ x| ≤ P) :
    ∃ M : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Icc (0:ℝ) 1 → Primal K f p → First f₀ p p₀ t c → Normalized f f₀ p₀ →
      ∀ x, |f x - f₀ x| ≤ M := by
  obtain ⟨E,hE,h⟩ := moment_envelope T B hp
  obtain ⟨N,hN⟩ := T.compact.exists_bound_of_continuousOn (dual_continuous T.extend B.growth)
  let v := (∫ z, E z) / volume.real K
  let L := Real.exp (v/3)
  have hl : 0 < L := Real.exp_pos _
  have hv : 0 < volume.real K := T.balanced.1
  have hL : (∫ z, E z) ≤ volume.real K * L^3 := by
    rw [mul_comm,← div_le_iff₀ hv]
    change v ≤ Real.exp (v/3)^3
    rw [← Real.exp_nat_mul,show (↑(3:ℕ):ℝ) * (v/3) = v by norm_num; ring]
    linarith [Real.add_one_le_exp v]
  refine ⟨28 * Metric.diam K * L + 2*N,?_⟩
  intro t c f p ht A he hn x
  have up (z : Plane) : |(fderiv ℝ p z).det| * ‖z‖^3 ≤ E z := by
    change |jacobian p z| * ‖z‖^3 ≤ E z
    rw [abs_of_pos (A.det_pos z)]
    exact h t c f p ht A he z
  have hi : Integrable (fun z => |(fderiv ℝ p z).det| * ‖z‖^3) := by
    have hm : AEStronglyMeasurable (fun z => |jacobian p z| * ‖z‖^3) volume :=
      (A.mass T).1.abs.aestronglyMeasurable.mul (show Continuous (fun z : Plane => ‖z‖^3) by fun_prop).aestronglyMeasurable
    refine hE.mono' hm (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact up z
  let g := Function.invFun p
  have hlp : Function.LeftInverse g p := Function.leftInverse_invFun A.injective
  have hs : Oscillation.Supporting K (dual f) g := by
    intro y hy z hz
    rw [← A.image T] at hy
    obtain ⟨a,rfl⟩ := hy
    rw [hlp a,A.value T]
    have e := fenchel A.growth hz a
    simp [dot] at e ⊢
    linarith
  obtain ⟨hi',hm⟩ := Oscillation.transport T.convex p A.jac A.injective (A.image T) hlp hi
  have h₁ (a : Plane) (ha : a ∈ K) (b : Plane) (hb : b ∈ K) := Oscillation.oscillation T.convex T.compact ⟨0,T.inside⟩ hs
    (dual_continuous T.extend A.growth) hi' hl (hm.trans_le ((integral_mono hi hE up).trans hL)) ha hb
  have h₂ (a : Plane) (ha : a ∈ K) (b : Plane) (hb : b ∈ K) :
      |dual f₀ a - dual f₀ b| ≤ 2*N := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by linarith [hN a ha,hN b hb])
  have : IsFiniteMeasure (jacMeasure p₀) :=
    ⟨by rw [B.total T]; exact T.compact.measure_lt_top⟩
  have hμ : 0 < (jacMeasure p₀).real univ := by
    rw [measureReal_def,B.total T]
    exact hv
  exact Oscillation.zero_mean _ hμ (A.diff_integrable T B) (by rw [B.jac_integral T];exact hn)
    (Oscillation.transform_oscillation (A.transform T) (B.transform T)
      h₁ h₂) x

/-- The actual unshifted second path equation at one, with its scalar, suffices
for a normalized real solution by changing coordinates. -/
theorem endpoint (T : Target K) (A : Primal K f p) (B : Primal K f₀ p₀)
    (he : Equation f f₀ p p₀ 1 c) :
    ∃ S : Solution (interior K), S.grad = p ∧ ∀ x, S.potential x = f x - c/3 := by
  let R := fun x : Plane => (1/3:ℝ) • x
  let ψ := fun x => 3*f (R x) - c
  let q := fun x => p (R x)
  let H := fun x => (1/3:ℝ) • LinearMap.toMatrix' (fderiv ℝ p (R x)).toLinearMap
  have dr : Differentiable ℝ R := by unfold R; fun_prop
  have hf := ((A.diff.comp dr).const_mul 3).sub_const c
  have hq := A.jac.comp dr
  have sec : SecondOrder ψ q H := by
    constructor
    · intro x d
      have h := ((A.second.grad (R x) (R d)).const_mul 3).sub_const c
      rw [show 3 * dot (p (R x)) (R d) = dot (q x) d by simp [dot,q,R];ring] at h
      simpa only [ψ,R,smul_add,smul_comm (1/3:ℝ) (_ : ℝ)] using h
    · intro x d i
      have h := A.second.hess (R x) (R d) i
      rw [show step (LinearMap.toMatrix' (fderiv ℝ p (R x)).toLinearMap) (R d) i =
          step (H x) d i by simp [H,R,step,dot];ring] at h
      simpa only [q,R,smul_add,smul_comm (1/3:ℝ) (_ : ℝ)] using h
  have pos (x d : Plane) (hd : d ≠ 0) : 0 < dot (step (H x) d) d := by
    rw [show dot (step (H x) d) d =
        (1/3:ℝ) * dot (step (LinearMap.toMatrix' (fderiv ℝ p (R x)).toLinearMap) d) d by
      simp [H,step,dot]; ring,Primal.matrix]
    exact mul_pos (by norm_num) (A.positive _ d hd)
  have eq (x : Plane) : (H x).det = Real.exp (-ψ x) := by
    have e := deshift A B he (R x)
    rw [jacobian] at e
    simp only [path,one_mul,sub_self,zero_mul,add_zero] at e
    unfold H
    rw [Matrix.det_smul,LinearMap.det_toMatrix']
    change _ * (fderiv ℝ p (R x)).det = _
    rw [e,show -ψ x = c - 3*f (R x) by unfold ψ;ring]
    norm_num
    ring
  have ri (x : Plane) : R ((3:ℝ) • x) = x := by unfold R; rw [smul_smul]; norm_num
  have im : range q = interior K := by
    rw [← A.image T]
    exact Subset.antisymm (range_subset_iff.mpr fun x => ⟨R x,rfl⟩)
      (range_subset_iff.mpr fun x => ⟨(3:ℝ) • x,by unfold q;rw [ri]⟩)
  refine ⟨⟨ψ,q,H,hf,hq,sec,pos,eq,im⟩,?_,?_⟩
  · funext x
    change p (R ((3:ℝ) • x)) = p x
    rw [ri]
  · intro x
    change (3*f (R ((3:ℝ) • x))-c)/3 = _
    rw [ri]
    ring

def Control (f f₀ : Plane → ℝ) (p p₀ : Plane → Plane) (c M D : ℝ) :=
  |c| ≤ D ∧ ∀ x, |f x - f₀ x| ≤ M ∧
    Real.exp (-(2*D)) ≤ jacobian p x / jacobian p₀ x ∧
    jacobian p x / jacobian p₀ x ≤ Real.exp (2*D)

/-- All estimates are for actual normalized solutions at the indicated times.
No hypotheses of solvability along either path are introduced here. -/
structure PathData (K : Set Plane) (f₀ : Plane → ℝ) (p₀ : Plane → Plane) : Prop where
  target : Target K
  reference : Primal K f₀ p₀
  mass : ReferenceMass K f₀
  start : First f₀ p₀ p₀ 0 0 ∧ Normalized f₀ f₀ p₀
  first : ∃ M P : ℝ, (∀ x, |ricci f₀ p₀ x| ≤ P) ∧
    ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Icc (0:ℝ) 1 → Primal K f p → First f₀ p p₀ t c → Normalized f f₀ p₀ →
      Control f f₀ p p₀ c M P
  join : ∀ (c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
    Primal K f p → First f₀ p p₀ 1 c → c = 0 ∧ Equation f f₀ p p₀ 0 0
  second : ∀ s : ℝ, 0 < s →
    ∃ M D : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Ico s 1 → Primal K f p → Equation f f₀ p p₀ t c → Normalized f f₀ p₀ →
      Control f f₀ p p₀ c M D
  finish : ∀ (c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
    Primal K f p → Equation f f₀ p p₀ 1 c →
    ∃ S : Solution (interior K), S.grad = p ∧ ∀ x, S.potential x = f x - c/3

theorem path_data (T : Target K) (B : Primal K f₀ p₀) (hp : ∀ x, |ricci f₀ p₀ x| ≤ P)
    (hm : ReferenceMass K f₀) : PathData K f₀ p₀ := by
  refine ⟨T,B,hm,first_start B,?_,fun _ _ _ A he => first_end T A B hm he,?_,
    fun _ _ _ A he => endpoint T A B he⟩
  · obtain ⟨M,hM⟩ := first_uniform T B hp
    refine ⟨M,P,hp,?_⟩
    intro t c f p ht A he hn
    obtain ⟨h,h'⟩ := first_ratio T B hp t c f p ht A he
    exact ⟨h,fun x => ⟨hM t c f p ht A he hn x,h' x⟩⟩
  · intro s hs
    obtain ⟨M,hM⟩ := uniform T B hs
    obtain ⟨D,hD⟩ := uniform_ratio T B hp hs
    refine ⟨M,D,?_⟩
    intro t c f p ht A he hn
    obtain ⟨h,h'⟩ := hD t c f p ht A he hn
    exact ⟨h,fun x => ⟨hM t c f p ht A he hn x,h' x⟩⟩

namespace Reference
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι]

def Both (v : ι → Vec) (z : Plane) :=
  ∃ (f₀ : Plane → ℝ) (p₀ : Plane → Plane) (b : ℝ),
    Oscillation.Transform (body v z) (fun y => u v z y + b) f₀ ∧ PathData (body v z) f₀ p₀

theorem both (v : ι → Vec) (z : Plane) (T : Target (body v z)) (r : RatioReady v z) :
    Both v z := by
  obtain ⟨f₀,p₀,B,h,⟨P,hP,_⟩,_⟩ := r
  obtain ⟨b,A,hm,hp⟩ := normalize T B hP
  refine ⟨fun x => f₀ x - b,p₀,b,?_,path_data T A hp hm⟩
  intro x
  obtain ⟨hs,y,hy,he⟩ := h x
  exact ⟨fun z hz => by linarith [hs z hz],y,hy,by linarith⟩

omit [Fintype ι] in
theorem pentagon_paths :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      Both PentagonToric.ray z := by
  obtain ⟨z,h,m,r⟩ := pentagon_ratio
  exact ⟨z,h,m,both _ _ (target _ _ GoodCone.Pentagon.dual_eq h.1 (minimum _ h)) r⟩

omit [Fintype ι] in
theorem hexagon_paths :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      Both HexagonToric.ray ![1,3*a] := by
  obtain ⟨a,ha,he,h,m,r⟩ := hexagon_ratio
  exact ⟨a,ha,he,h,m,both _ _ (target _ _ GoodCone.Hexagon.dual_eq h.1 (minimum _ h)) r⟩

#print axioms density_mass
#print axioms normalize
#print axioms first_scalar
#print axioms first_end
#print axioms first_start
#print axioms moment_envelope
#print axioms first_uniform
#print axioms endpoint
#print axioms path_data
#print axioms both
#print axioms pentagon_paths
#print axioms hexagon_paths
end Reference
end PolarVolumes.Transverse.Input

