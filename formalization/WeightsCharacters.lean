import WeightsSplit

noncomputable section
open Real Module Submodule P2B
namespace P3A

theorem circlePower (f : Circle →* Circle) (hf : Continuous f) :
    ∃! n : ℤ, ∀ u : Circle, f u = u ^ n := by
  obtain ⟨c,hc⟩ := rotationSpeed (fun t => f (Circle.exp t)) (hf.comp Circle.exp.continuous)
    (by rw [Circle.exp_zero, map_one]) (fun t s => by rw [Circle.exp_add, map_mul])
  obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp (show Circle.exp (2*π*c) = 1 by
    rw [← hc,Circle.exp_two_pi,map_one])
  have he : c = n := mul_left_cancel₀ (show 2*π ≠ 0 by positivity) (hn.trans (mul_comm _ _))
  refine ⟨n,?_,?_⟩
  · intro u
    obtain ⟨x,rfl⟩ := Circle.exp_surjective u
    rw [hc,he,mul_comm,Circle.exp_intCast_mul]
  · intro m hm
    apply Int.cast_injective (α := ℝ)
    rw [← he]
    apply eq_speed
    intro t
    rw [← hc,hm,mul_comm,Circle.exp_intCast_mul]

variable {H : Subgroup T} (e : H ≃ₜ* T2)

def axis (i : Fin 2) : Circle →* H :=
  e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : Fin 2 => Circle) i)

theorem axis_cont (i : Fin 2) : Continuous (axis e i) :=
  e.symm.continuous.comp (continuous_mulSingle (A := fun _ : Fin 2 => Circle) i)

@[simp] theorem axis_image (i : Fin 2) (u : Circle) : e (axis e i u) = Pi.mulSingle i u :=
  e.apply_symm_apply _

theorem characterBasis (f : H →* Circle) (hf : Continuous f) :
    ∃! n : Z 2, ∀ h, f h = e h 0 ^ (n 0) * e h 1 ^ (n 1) := by
  have ex (i : Fin 2) : ∃! n : ℤ, ∀ u : Circle, f (axis e i u) = u ^ n :=
    circlePower (f.comp (axis e i)) (hf.comp (axis_cont e i))
  choose n hn using fun i => (ex i).exists
  refine ⟨n,?_,?_⟩
  · intro h
    have eq : h = axis e 0 (e h 0) * axis e 1 (e h 1) := by
      apply e.injective
      rw [map_mul,axis_image,axis_image]
      funext i
      fin_cases i <;> simp
    rw [← hn,← hn,← map_mul,← eq]
  · intro m hm
    funext i
    apply (ex i).unique _ (hn i)
    intro u
    rw [hm,axis_image]
    fin_cases i <;> simp

theorem cocharacterBasis (f : Circle →* H) (hf : Continuous f) :
    ∃! n : Z 2, ∀ u i, e (f u) i = u ^ (n i) := by
  have ex (i : Fin 2) : ∃! n : ℤ, ∀ u : Circle, e (f u) i = u ^ n := by
    let g : Circle →* Circle := MonoidHom.mk' (fun u => e (f u) i)
      (by intro u v; rw [map_mul,map_mul];rfl)
    exact circlePower g ((continuous_apply i).comp (e.continuous.comp hf))
  choose n hn using fun i => (ex i).exists
  exact ⟨n, fun u i => hn i u, fun m hm =>
    funext fun i => (ex i).unique (fun u => hm u i) (hn i)⟩

def coordZ (i : Fin 2) : Z 2 := Pi.single i 1

theorem coord_exp (i : Fin 2) (t : ℝ) :
    expV (t • ivec (coordZ i)) = Pi.mulSingle i (Circle.exp t) := by
  funext j
  by_cases eq : j = i
  · subst j; simp [expV,ivec,coordZ]
  · simp [expV,ivec,coordZ,eq]

theorem primitiveAxes (Q : (Circle × T2) ≃ₜ* T)
    (U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3) (A : (ℝ × E 2) ≃ₗ[ℝ] E 3)
    (hU : ∀ (m : ℤ) y, A (m,ivec y) = ivec (U (m,y)))
    (hq : ∀ t x, Q (Circle.exp t,expV x) = expV (A (t,x)))
    (sq : ∀ u : T2, Q (1,u) = (e.symm u).val) (i : Fin 2) :
    Primitive (U (0,coordZ i)) ∧
    ∀ t, (axis e i (Circle.exp t)).val = wind (U (0,coordZ i)) t := by
  have eq (t : ℝ) : (axis e i (Circle.exp t)).val = wind (U (0,coordZ i)) t := by
    change (e.symm (Pi.mulSingle i (Circle.exp t))).val =
      expV (t • ivec (U (0,coordZ i)))
    rw [← sq, ← coord_exp, ← hU, Int.cast_zero, ← map_smul, Prod.smul_mk,
      smul_zero, ← hq, Circle.exp_zero]
  refine ⟨primitive_of_unit_weight _ ?_,eq⟩
  intro t h
  have hh : axis e i (Circle.exp t) = 1 := Subtype.ext ((eq t).trans h)
  have he := congrArg e hh
  rw [axis_image,map_one] at he
  simpa using congrFun he i

#check circlePower
#print axioms circlePower
#check characterBasis
#print axioms characterBasis
#check cocharacterBasis
#print axioms cocharacterBasis
#check primitiveAxes
#print axioms primitiveAxes
end P3A