import Results.ClosedQuadrant
import Results.CanonicalGlue

noncomputable section
namespace PolarVolumes.Analytic.Patch
open Area Transverse Transverse.Label ConeHessian Levi Toric Set Filter
open PentagonToric (Vec)
open scoped ContDiff Topology ComplexConjugate
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
variable (P : Patch v)

def logSq (a : ℂ) := Real.log (Complex.normSq a)
def row (p : Vec) (x : Space) : ℝ := p.1 * x 0 + p.2.1 * x 1 + p.2.2 * x 2

omit [Fintype ι] in
theorem log_monomial (u : W) (i : Fin 3) :
    logSq (P.expo u i) = row (P.weights i) (logReal u) := by
  have h (j : Fin 3) (n : ℤ) : ‖uniformize u j ^ n‖ ^ 2 = Real.exp (n * logReal u j) := by
    rw [uniformize,← Complex.exp_int_mul,Complex.norm_exp,sq,← Real.exp_add]
    simp [logReal,Complex.mul_re,Complex.div_ofNat_re]
    ring_nf
  simp only [logSq,Complex.normSq_eq_norm_sq,expo,diagonal,Pi.one_apply,mul_one,χ,
    norm_mul,mul_pow,h,← Real.exp_add,Real.log_exp,row]
  
def logs (a : W) (i : Fin 3) := logSq (a i)

omit [Fintype ι] in
theorem log_inverse (u : W) :
    let a := logs (P.expo u)
    let x := logReal u
    x 0 = a 0 * (v P.i).1 + a 1 * (v P.j).1 + a 2 * P.c.1 ∧
    x 1 = a 0 * (v P.i).2.1 + a 1 * (v P.j).2.1 + a 2 * P.c.2.1 ∧
    x 2 = a 0 + a 1 := by
  let a := v P.i
  let b := v P.j
  let c := P.c
  have E : (a.1:ℝ) * (b.2.1 * c.2.2 - (b.2.2:ℝ) * c.2.1) -
      a.2.1 * ((b.1:ℝ) * c.2.2 - (b.2.2:ℝ) * c.1) +
      a.2.2 * ((b.1:ℝ) * c.2.1 - (b.2.1:ℝ) * c.1) = 1 := by
    have q := P.hd
    unfold PentagonToric.det at q
    exact_mod_cast q
  simp only [a,b,c,P.hv,P.hc,Int.cast_zero,Int.cast_one] at E
  dsimp only [logs]
  simp only [P.log_monomial,show P.weights 0 = cross (v P.j) P.c from rfl,
    show P.weights 1 = cross P.c (v P.i) from rfl,show P.weights 2 = cross (v P.i) (v P.j) from rfl,
    row,cross,Int.cast_sub,Int.cast_mul,P.hv,P.hc,Int.cast_one,Int.cast_zero]
  refine ⟨?_,?_,?_⟩
  · linear_combination -logReal u 0 * E
  · linear_combination -logReal u 1 * E
  · linear_combination -logReal u 2 * E

lemma sq_reg : ContDiff ℝ ∞ (fun a : ℂ => Complex.normSq a) := by
  simp only [Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

def heightVec : Plane := ![(P.c.1 : ℝ),(P.c.2.1 : ℝ)]

variable (U : Transverse.Label.Frame v F z)
def arg (a : W) : Plane := fun i =>
  Complex.normSq (a i.castSucc) * Real.exp (logs a 2 * U.B ((3:ℝ) • P.heightVec) i)

lemma arg_smooth (a : W) (ha : a ∈ cylinder) : ContDiffAt ℝ ∞ (P.arg U) a := by
  have c (i : Fin 3) : ContDiffAt ℝ ∞ (fun x : W => Complex.normSq (x i)) a :=
    sq_reg.contDiffAt.comp a (contDiffAt_apply ℝ (fun _ : Fin 3 => ℂ) _ a)
  have d : ContDiffAt ℝ ∞ (fun x => logs x 2) a :=
    (c 2).log (Complex.normSq_pos.mpr ha).ne'
  rw [contDiffAt_pi]
  intro i
  exact (c _).mul (d.mul contDiffAt_const).exp

variable (hh : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
variable (h0 : U.i 0 = P.i) (h1 : U.i 1 = P.j)
include hh h0 h1

lemma log_shift (w : W) :
    (3:ℝ) • transverse z (logReal w) =
      logs (P.expo w) 0 • normal F z (U.i 0) +
      logs (P.expo w) 1 • normal F z (U.i 1) +
      logs (P.expo w) 2 • ((3:ℝ) • P.heightVec) := by
  have px (j) : F.p j 0 = (v j).1 := by
    simpa [GoodCone.form,dot] using (hh (0,![1,0]) j).symm
  have py (j) : F.p j 1 = (v j).2.1 := by
    simpa [GoodCone.form,dot] using (hh (0,![0,1]) j).symm
  obtain ⟨e,f,g⟩ := P.log_inverse w
  rw [h0,h1]
  apply plane_ext
  · change 3 * (logReal w 0 - z 0 * logReal w 2) = _
    rw [e,g]
    simp [normal,px,heightVec]
    ring
  · change 3 * (logReal w 1 - z 1 * logReal w 2) = _
    rw [f,g]
    simp [normal,py,heightVec]
    ring

lemma log_arg (w : W) : U.B ((3:ℝ) • transverse z (logReal w)) =
    fun j => Real.log (P.arg U (P.expo w) j) := by
  rw [P.log_shift U hh h0 h1 w,map_add,map_add,map_smul,map_smul,map_smul,U.axes,U.axes]
  ext j
  rw [arg,Real.log_mul (Complex.normSq_pos.mpr (P.expo_torus w j.castSucc)).ne'
    (Real.exp_pos _).ne',Real.log_exp]
  fin_cases j <;> simp [unitAxes,logs,logSq]

lemma cancel_height (w : W) :
    logReal w 2 + dot ((3:ℝ) • transverse z (logReal w)) U.q =
    logs (P.expo w) 2 * dot ((3:ℝ) • P.heightVec) U.q := by
  have ha (i) : dot (normal F z (U.i i)) U.q = -1 := by
    have m := U.labels 0 i
    simp only [map_zero,add_zero,Pi.zero_apply] at m
    rw [Label.affine v F z hh] at m
    linarith
  rw [P.log_shift U hh h0 h1 w,(P.log_inverse w).2.2]
  have m (a : Plane) : dot a U.q = cotL a U.q := rfl
  rw [m,map_add,map_add,map_smul,map_smul,map_smul,add_apply,add_apply,
    smul_apply,smul_apply,smul_apply]
  simp only [smul_eq_mul,← m,ha]
  ring

variable [Nonempty ι]
theorem local_from_data (d : Data v F z) (hz : z ∈ interior F.body)
    (hq : U.q ∈ body v z) (hrest : ∀ i ∈ U.rest, 0 < ℓ v z U.q i) :
    ∀ a ∈ cylinder, ∃ f : W → ℝ, 0 < f a ∧ ContDiffAt ℝ ∞ f a ∧
      ∀ᶠ y in 𝓝 a, ∀ w, P.expo w = y →
        f y = cone z (d.primal hz hh P.hv).potential (logReal w) := by
  intro a ha
  obtain ⟨φ,hφ⟩ := U.extension hh P.hv d hz hq hrest (P.arg U a)
    (fun _ => mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le)
  let c := dot ((3:ℝ) • P.heightVec) U.q
  refine ⟨fun x => Real.exp ((logs x 2 * c + φ (P.arg U x))/3),Real.exp_pos _,?_,?_⟩
  · have g : ContDiffAt ℝ ∞ (fun x : W => logs x 2) a :=
      (sq_reg.contDiffAt.comp a (contDiffAt_apply ℝ (fun _ : Fin 3 => ℂ) _ a)).log (Complex.normSq_pos.mpr ha).ne'
    exact (((g.mul contDiffAt_const).add
      (hφ.self_of_nhds.1.comp _ (P.arg_smooth U a ha))).div_const 3).exp
  · filter_upwards [(P.arg_smooth U a ha).continuousAt.eventually hφ] with b hb
    rintro w rfl
    have hp (i) : 0 < P.arg U (P.expo w) i :=
      mul_pos (Complex.normSq_pos.mpr (P.expo_torus w _)) (Real.exp_pos _)
    rw [hb.2.2 hp _ (P.log_arg U hh h0 h1 w)]
    change Real.exp _ = Real.exp (logReal w 2 / 3 +
      (d.asDual hz hh P.hv).ψ ((3:ℝ) • transverse z (logReal w)) / 3)
    unfold c
    rw [← P.cancel_height U hh h0 h1 w]
    congr 1
    ring

#print axioms local_from_data
end PolarVolumes.Analytic.Patch
