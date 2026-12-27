import Results.GradientMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Results.SupportGrowth

/-! A global classical solution of the normalized transverse equation for the
unimodular triangle. All coordinates and measures come from Results.GradientMeasure. -/
noncomputable section
namespace PolarVolumes.Simplex
open Area ConeHessian Transverse GoodCone Set MeasureTheory
open scoped ContDiff Real

def vertex : Fin 3 → Plane := ![![0,0],![1,0],![0,1]]
def outward : Fin 3 → Plane := ![![0,-1],![1,1],![-1,0]]
def ray : Fin 3 → PentagonToric.Vec := ![(0,0,1),(1,0,1),(0,1,1)]
def z : Plane := ![1/3,1/3]

def fan : Fan (Fin 3) where
  p := vertex
  u := outward
  prev := ![2,0,1]
  next := ![1,2,0]
  inj := by
    intro i j h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    fin_cases i <;> fin_cases j <;> (try rfl) <;> norm_num [vertex] at h₀ <;> norm_num [vertex] at h₁
  rot := by
    intro i y
    fin_cases i <;> norm_num [wedge,dot,vertex,outward]
  ends := by decide
  face := by
    intro i
    fin_cases i <;> norm_num [dot,vertex,outward]
  support := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dot,vertex,outward]
  pos := by
    intro i
    fin_cases i <;> norm_num [wedge,outward]

theorem dual_eq (u : ℝ × Plane) (i : Fin 3) :
    form (ray i) u = u.1 + dot (fan.p i) u.2 := by
  fin_cases i <;> norm_num [form,ray,fan,vertex,dot]

theorem inside : z ∈ interior fan.body := by
  rw [fan.interior_iff]
  intro i
  fin_cases i <;> norm_num [Fan.slack,fan,dot,z,vertex,outward]

theorem area : fan.polarArea z = 27/2 := by
  rw [fan.area_formula z inside]
  norm_num [Fan.slack,fan,dot,wedge,z,vertex,outward,Fin.sum_univ_succ]

theorem target_area : (volume (body ray z)).toReal = 3/2 := by
  rw [Transverse.measure fan ray dual_eq z,area]
  norm_num

def A (s : Plane) := Real.exp (s 0 / 3)
def B (s : Plane) := Real.exp (s 1 / 3)
def C (s : Plane) := Real.exp (-(s 0 + s 1) / 3)
def Z (s : Plane) := A s + B s + C s
def ψ (s : Plane) := 3 * Real.log (Z s)
def q (s : Plane) : Plane := ![(A s - C s) / Z s,(B s - C s) / Z s]

def H (s : Plane) : Mat :=
  let a := A s
  let b := B s
  let c := C s
  let d := 3 * Z s ^ 2
  !![(a*b+4*a*c+b*c)/d,(-a*b+2*a*c+2*b*c)/d;
    (-a*b+2*a*c+2*b*c)/d,(a*b+a*c+4*b*c)/d]

theorem Z_pos (s : Plane) : 0 < Z s := by
  unfold Z A B C
  positivity

theorem smooth : ContDiff ℝ ∞ ψ := by
  unfold ψ
  exact contDiff_const.mul ((show ContDiff ℝ ∞ Z by unfold Z A B C; fun_prop).log
    fun s => (Z_pos s).ne')

theorem smooth_q : ContDiff ℝ ∞ q := by
  apply contDiff_pi.mpr
  intro i
  have ha : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hb : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have hc : ContDiff ℝ ∞ C := by unfold C; fun_prop
  have hz : ContDiff ℝ ∞ Z := (ha.add hb).add hc
  fin_cases i
  · exact (ha.sub hc).div hz (fun s => (Z_pos s).ne')
  · exact (hb.sub hc).div hz (fun s => (Z_pos s).ne')

lemma dA (s h : Plane) :
    HasDerivAt (fun t : ℝ => A (s + t • h)) (A s * (h 0 / 3)) 0 := by
  simpa [A] using ((((hasDerivAt_id' (0:ℝ)).mul_const (h 0)).const_add (s 0)).div_const 3).exp

lemma dB (s h : Plane) :
    HasDerivAt (fun t : ℝ => B (s + t • h)) (B s * (h 1 / 3)) 0 := by
  simpa [B] using ((((hasDerivAt_id' (0:ℝ)).mul_const (h 1)).const_add (s 1)).div_const 3).exp

lemma dC (s h : Plane) :
    HasDerivAt (fun t : ℝ => C (s + t • h)) (C s * (-(h 0 + h 1) / 3)) 0 := by
  have da := ((hasDerivAt_id' (0:ℝ)).mul_const (h 0)).const_add (s 0)
  have db := ((hasDerivAt_id' (0:ℝ)).mul_const (h 1)).const_add (s 1)
  simpa [C] using (((da.add db).neg).div_const 3).exp

theorem second : SecondOrder ψ q H := by
  constructor
  · intro s h
    have hz := ((dA s h).add (dB s h)).add (dC s h)
    have dh := (hz.log (by simpa [Z] using (Z_pos s).ne')).const_mul 3
    unfold ψ Z
    convert dh using 1
    simp [q,dot,Z]
    ring
  · intro s h i
    have hz := ((dA s h).add (dB s h)).add (dC s h)
    have hn := (Z_pos s).ne'
    fin_cases i
    · have dh := ((dA s h).sub (dC s h)).div hz (by simpa [Z] using hn)
      convert dh using 1
      · rfl
      simp [step,H,dot,Z]
      unfold Z at hn
      field_simp
      ring
    · have dh := ((dB s h).sub (dC s h)).div hz (by simpa [Z] using hn)
      convert dh using 1
      · rfl
      simp [step,H,dot,Z]
      unfold Z at hn
      field_simp
      ring

theorem determinant (s : Plane) : (H s).det = Real.exp (-ψ s) := by
  have habc : A s * B s * C s = 1 := by
    unfold A B C
    rw [← Real.exp_add,← Real.exp_add,show s 0/3 + s 1/3 + -(s 0+s 1)/3 = 0 by ring,
      Real.exp_zero]
  have hZ := Z_pos s
  have hs : Real.exp (-ψ s) = (Z s ^ 3)⁻¹ := by
    rw [ψ,Real.exp_neg,show (3:ℝ) * Real.log (Z s) = (↑(3:ℕ) : ℝ) * Real.log (Z s) by norm_num,
      Real.exp_nat_mul,Real.exp_log hZ]
  rw [hs]
  have h : (H s).det = A s * B s * C s / Z s ^ 3 := by
    simp [Matrix.det_fin_two,H]
    field_simp
    unfold Z
    ring
  rw [h,habc,one_div]

lemma quadratic (s h : Plane) :
    dot (step (H s) h) h =
     (A s * B s * (h 0 - h 1)^2 + A s * C s * (2*h 0+h 1)^2 +
       B s * C s * (h 0+2*h 1)^2) / (3 * Z s ^ 2) := by
  simp [step,H,dot]
  ring

theorem positive (s h : Plane) (hne : h ≠ 0) : 0 < dot (step (H s) h) h := by
  have ha : 0 < A s := Real.exp_pos _
  have hb : 0 < B s := Real.exp_pos _
  have hc : 0 < C s := Real.exp_pos _
  have hz := Z_pos s
  rw [quadratic]
  apply div_pos _ (by positivity)
  by_cases hd : h 0 - h 1 = 0
  · have he : 2*h 0+h 1 ≠ 0 := by
      intro he
      apply hne
      funext i
      fin_cases i <;> simp <;> linarith
    positivity
  · positivity

def α (y : Plane) := (1+2*y 0-y 1)/3
def β (y : Plane) := (1-y 0+2*y 1)/3
def γ (y : Plane) := (1-y 0-y 1)/3

lemma weights (y : Plane) :
    γ y = form (ray 0) (lift z y) ∧ α y = form (ray 1) (lift z y) ∧
    β y = form (ray 2) (lift z y) := by
  norm_num [α,β,γ,z,ray,form,lift,dot]
  constructor
  · ring
  · constructor <;> ring

lemma target (y : Plane) :
    y ∈ interior (body ray z) ↔ 0 < α y ∧ 0 < β y ∧ 0 < γ y := by
  rw [open_target fan ray dual_eq z]
  obtain ⟨h0,h1,h2⟩ := weights y
  rw [h0,h1,h2]
  constructor
  · exact fun h => ⟨h 1,h 2,h 0⟩
  · rintro ⟨a,b,c⟩ i
    fin_cases i
    · exact c
    · exact a
    · exact b

lemma weights_grad (s : Plane) :
    α (q s) = A s / Z s ∧ β (q s) = B s / Z s ∧ γ (q s) = C s / Z s := by
  have hz := Z_pos s
  simp [α,β,γ,q]
  constructor
  · field_simp; unfold Z; ring
  · constructor <;> field_simp <;> unfold Z <;> ring

/-- The inverse barycentric parametrization uses the two independent log ratios. -/
def inverse (y : Plane) : Plane :=
  ![2*Real.log (α y)-Real.log (β y)-Real.log (γ y),
    2*Real.log (β y)-Real.log (α y)-Real.log (γ y)]

theorem right_inverse (y : Plane) (hy : y ∈ interior (body ray z)) : q (inverse y) = y := by
  obtain ⟨ha,hb,hc⟩ := (target y).mp hy
  let r := Real.exp (-(Real.log (α y) + Real.log (β y) + Real.log (γ y))/3)
  have hr : 0 < r := Real.exp_pos _
  have ea : A (inverse y) = α y * r := by
    calc
      _ = Real.exp (Real.log (α y)) * r := by
        unfold A r
        rw [← Real.exp_add]
        congr 1
        simp [inverse]
        ring
      _ = _ := by rw [Real.exp_log ha]
  have eb : B (inverse y) = β y * r := by
    calc
      _ = Real.exp (Real.log (β y)) * r := by
        unfold B r
        rw [← Real.exp_add]
        congr 1
        simp [inverse]
        ring
      _ = _ := by rw [Real.exp_log hb]
  have ec : C (inverse y) = γ y * r := by
    calc
      _ = Real.exp (Real.log (γ y)) * r := by
        unfold C r
        rw [← Real.exp_add]
        congr 1
        simp [inverse]
        ring
      _ = _ := by rw [Real.exp_log hc]
  have ez : Z (inverse y) = r := by
    rw [Z,ea,eb,ec]
    unfold α β γ
    ring
  funext i
  fin_cases i <;> simp [q,ea,eb,ec,ez] <;> field_simp <;> simp only [α,β,γ] <;> ring

theorem image : range q = interior (body ray z) := by
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨ha,hb,hc⟩ := weights_grad s
    rw [target,ha,hb,hc]
    exact ⟨div_pos (Real.exp_pos _) (Z_pos s),div_pos (Real.exp_pos _) (Z_pos s),
      div_pos (Real.exp_pos _) (Z_pos s)⟩
  · exact fun hy => ⟨inverse y,right_inverse y hy⟩

def solution : Solution (interior (body ray z)) where
  ψ := ψ
  q := q
  H := H
  differentiable := smooth.differentiable (by simp)
  differentiable_q := smooth_q.differentiable (by simp)
  second := second
  positive := positive
  equation := determinant
  target := image

def support (s : Plane) := max (max (s 0) (s 1)) (-(s 0+s 1))

theorem support_max (s : Plane) :
    IsGreatest ((fun y => dot y s) '' body ray z) (support s) := by
  constructor
  · unfold support
    rcases max_choice (max (s 0) (s 1)) (-(s 0+s 1)) with e|e <;> rw [e]
    · rcases max_choice (s 0) (s 1) with d|d <;> rw [d]
      · refine ⟨![1,0],?_,by simp [dot]⟩
        intro i
        fin_cases i <;> norm_num [form,ray,lift,z,dot]
      · refine ⟨![0,1],?_,by simp [dot]⟩
        intro i
        fin_cases i <;> norm_num [form,ray,lift,z,dot]
    · refine ⟨![-1,-1],?_,by simp [dot]; ring⟩
      intro i
      fin_cases i <;> norm_num [form,ray,lift,z,dot]
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨h0,h1,h2⟩ := weights y
    have ha : 0 ≤ α y := h1.symm ▸ hy 1
    have hb : 0 ≤ β y := h2.symm ▸ hy 2
    have hc : 0 ≤ γ y := h0.symm ▸ hy 0
    have he : dot y s = α y * s 0 + β y * s 1 + γ y * (-(s 0+s 1)) := by
      unfold dot α β γ
      ring
    change dot y s ≤ support s
    rw [he]
    have h₁ : s 0 ≤ support s := le_trans (le_max_left _ _) (le_max_left _ _)
    have h₂ : s 1 ≤ support s := le_trans (le_max_right _ _) (le_max_left _ _)
    have h₃ : -(s 0+s 1) ≤ support s := le_max_right _ _
    have sum : α y + β y + γ y = 1 := by unfold α β γ; ring
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
      (mul_le_mul_of_nonneg_left h₂ hb)) (mul_le_mul_of_nonneg_left h₃ hc)).trans
        (by rw [← add_mul,← add_mul,sum,one_mul])

theorem growth (s : Plane) : support s ≤ ψ s ∧ ψ s ≤ support s + 3 * Real.log 3 := by
  have ha : 0 < A s := Real.exp_pos _
  have hb : 0 < B s := Real.exp_pos _
  have hc : 0 < C s := Real.exp_pos _
  have h₁ : s 0 ≤ support s := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₂ : s 1 ≤ support s := le_trans (le_max_right _ _) (le_max_left _ _)
  have h₃ : -(s 0+s 1) ≤ support s := le_max_right _ _
  unfold ψ
  constructor
  · have le : Real.exp (support s / 3) ≤ Z s := by
      unfold support Z
      rcases max_choice (max (s 0) (s 1)) (-(s 0+s 1)) with e|e <;> rw [e]
      · rcases max_choice (s 0) (s 1) with d|d <;> rw [d]
        · change A s ≤ _
          linarith
        · change B s ≤ _
          linarith
      · change C s ≤ _
        linarith
    have h := Real.log_le_log (Real.exp_pos _) le
    rw [Real.log_exp] at h
    linarith
  · have aa : A s ≤ Real.exp (support s / 3) := Real.exp_le_exp.mpr (by linarith)
    have ab : B s ≤ Real.exp (support s / 3) := Real.exp_le_exp.mpr (by linarith)
    have ac : C s ≤ Real.exp (support s / 3) := Real.exp_le_exp.mpr (by linarith)
    have le : Z s ≤ 3 * Real.exp (support s / 3) := by unfold Z; linarith
    have h := Real.log_le_log (Z_pos _) le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
    linarith

theorem support_growth : Growth (body ray z) ψ where
  lower := by
    refine ⟨0,?_⟩
    intro s y hy
    rw [add_zero]
    exact ((support_max s).2 (mem_image_of_mem (fun u => dot u s) hy)).trans (growth s).1
  upper := by
    refine ⟨3 * Real.log 3,?_⟩
    intro s
    obtain ⟨y,hy,e⟩ := (support_max s).1
    refine ⟨y,hy,?_⟩
    change dot y s = support s at e
    rw [e]
    exact (growth s).2

theorem strict : StrictConvexOn ℝ univ ψ :=
  strict_of_positive second positive smooth.continuous

theorem reeb_direction : Comparison.direction z = ![1,1,3] := by
  funext i
  fin_cases i <;> norm_num [Comparison.direction,z]

theorem cone_eq (x : Space) : cone z solution.potential x =
    Real.exp (x 0) + Real.exp (x 1) + Real.exp (x 2-x 0-x 1) := by
  have φ (s : Plane) : solution.potential s = Real.log (Z ((3:ℝ) • s)) := by
    change (3 * Real.log (Z ((3:ℝ) • s))) / 3 = _
    ring
  rw [cone,φ,Real.exp_add,Real.exp_log (Z_pos _),Z,A,B,C,mul_add,mul_add,
    ← Real.exp_add,← Real.exp_add,← Real.exp_add]
  simp [transverse,z]
  ring_nf

theorem density (x : Space) :
    (hessian (cone z solution.potential) x).det = Real.exp (x 2) :=
  solution.cone_density z x

theorem pushforward :
    (Solution.normalized.restrict (logCut z solution.potential)).map
      (gradient (cone z solution.potential)) = volume.restrict (Truncation.metricCut fan z) :=
  Solution.normalized_pushforward ray fan dual_eq z inside solution

theorem mass : (Solution.normalized (logCut z solution.potential)).toReal = 1/48 := by
  rw [← solution.normalized_density z,cut_mass ray fan dual_eq solution.second_scaled
    solution.positive_scaled solution.differentiable_potential solution.differentiable_grad
    z inside solution.range_grad,Truncation.metric_eq,
    Truncation.cone_real fan z inside _ (by norm_num),area]
  norm_num

theorem ratio_one :
    6 * ((Solution.normalized.prod volume) (logCut z solution.potential ×ˢ angles)).toReal / π^3 =
      1 := by
  rw [Solution.normalized_ratio ray fan dual_eq z inside solution,area]
  norm_num

theorem via_growth :
    solutionOfGrowth (Transverse.convex fan ray dual_eq z)
      ⟨0,zero_interior fan ray dual_eq z⟩ support_growth solution.differentiable
      solution.differentiable_q second positive determinant = solution := rfl

#print axioms area
#print axioms target_area
#print axioms smooth
#print axioms second
#print axioms determinant
#print axioms positive
#print axioms image
#print axioms solution
#print axioms strict
#print axioms support_growth
#print axioms via_growth
#print axioms cone_eq
#print axioms density
#print axioms pushforward
#print axioms mass
#print axioms ratio_one
end PolarVolumes.Simplex

