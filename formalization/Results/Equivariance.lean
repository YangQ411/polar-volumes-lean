import Results.MomentBridge

noncomputable section
namespace PolarVolumes.Moment
open Toric Reduction Reduction.Patch AddMonoidAlgebra
open PentagonToric (Vec)

/-- The standard integral character on the effective torus in height-last order. -/
def chi (t : T) (m : Vec) : ℂ := exp (m.1 • t 0 + m.2.1 • t 1 + m.2.2 • t 2)

theorem chi_ne (t : T) (m : Vec) : chi t m ≠ 0 := by
  apply norm_ne_zero_iff.mp
  simp [chi]

theorem chi_add (t u : T) (m : Vec) : chi (t+u) m = chi t m * chi u m := by
  unfold chi
  rw [← exp_add]
  congr 1
  simp only [Pi.add_apply,smul_add]
  abel

theorem chi_weight (t : T) (m n : Vec) : chi t (m+n) = chi t m * chi t n := by
  unfold chi
  rw [← exp_add]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add,add_smul]
  abel

theorem chi_cont (m : Vec) : Continuous fun t => chi t m := by
  apply continuous_subtype_val.comp
  apply AddCircle.continuous_toCircle.comp
  fun_prop

variable {ι : Type} [Fintype ι] {v : ι → Vec}

section
omit [Fintype ι]

/-- Character multiplication on the monomial basis determines an actual complex point. -/
def twistPoint (t : T) (F : Point v) : Point v :=
  AddMonoidAlgebra.lift ℂ ℂ (lattice v) {
    toFun := fun a => chi t a.toAdd.val * charValue F a.toAdd
    map_one' := by
      change chi t 0 * charValue F 0 = 1
      simp [chi,char_zero]
    map_mul' := by
      intro a b
      change chi t (a.toAdd.val + b.toAdd.val) * charValue F (a.toAdd + b.toAdd) = _
      rw [chi_weight,char_add,mul_mul_mul_comm] }

theorem twistPoint_single (t : T) (F : Point v) (a : lattice v) :
    twistPoint t F (single a 1) = chi t a.val * F (single a 1) := by
  rw [twistPoint,AddMonoidAlgebra.lift_single,one_smul]
  rfl

def twist (t : T) (y : target v) : target v :=
  ⟨fun a => chi t a.val * y.val a, by
    obtain ⟨⟨F,hF⟩,a,ha,hn⟩ := y.property
    refine ⟨⟨twistPoint t F,fun b => ?_⟩,a,ha,mul_ne_zero (chi_ne t _) hn⟩
    rw [twistPoint_single,hF]⟩

theorem twist_zero (y : target v) : twist 0 y = y := by
  apply Subtype.ext
  funext a
  simp [twist,chi]

theorem twist_add (a b : T) (y : target v) : twist (a+b) y = twist a (twist b y) := by
  apply Subtype.ext
  funext m
  simp [twist,chi_add,mul_assoc]

@[instance_reducible] def characterAction (v : ι → Vec) : AddAction T (target v) where
  vadd := twist
  zero_vadd := twist_zero
  add_vadd := twist_add

theorem twist_cont (v : ι → Vec) :
    Continuous fun p : T × target v => twist p.1 p.2 := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro m
  exact ((chi_cont m.val).comp continuous_fst).mul
    ((continuous_apply m).comp (continuous_subtype_val.comp continuous_snd))

end

theorem phase_monomial (a : Phase ι) (x : ι → ℂ) (m : lattice v) :
    mono v (fun k => exp (a k) * x k) m = chi (β v a) m.val * mono v x m := by
  classical
  have hs (f : ι → U) (s : Finset ι) : exp (∑ k ∈ s, f k) = ∏ k ∈ s, exp (f k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s h ih => rw [Finset.sum_insert h,exp_add,ih,Finset.prod_insert h]
  have hn (x : U) (n : ℕ) : exp (n • x) = exp x ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,exp_add,ih,pow_succ]
  have he (k : ι) : exp (a k) ^ (ev (v k) m.val).toNat = exp (ev (v k) m.val • a k) := by
    rw [← hn,← natCast_zsmul,Int.toNat_of_nonneg (m.property k)]
  have h (k : ι) : ev (v k) m.val • a k =
      m.val.1 • (rays v k 0 • a k) + m.val.2.1 • (rays v k 1 • a k) +
      m.val.2.2 • (rays v k 2 • a k) := by
    simp only [ev,add_smul,← mul_smul]
    rw [mul_comm (v k).1,mul_comm (v k).2.1,mul_comm (v k).2.2]
    rfl
  simp only [mono,mul_pow,Finset.prod_mul_distrib,he,← hs,h,Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rfl

/-- The effective residual action on the punctured quotient fixes radius
and acts on the link by the same torus as in the rank calculation. -/
def radialAct (s : Splitting v) (t : T) (q : Punctured v) : Punctured v :=
  (radialProduct v).symm ((radialProduct v q).1,s.act t (radialProduct v q).2)

theorem radialAct_apply (s : Splitting v) (t : T) (r : Radius) (z : Link v) :
    radialAct s t ((radialProduct v).symm (r,z)) = (radialProduct v).symm (r,s.act t z) := by
  simp [radialAct]

@[instance_reducible] def quotientAction (s : Splitting v) : AddAction T (Punctured v) where
  vadd := radialAct s
  zero_vadd q := by
    change radialAct s 0 q = q
    simp [radialAct,s.act_zero]
  add_vadd a b q := by
    change radialAct s (a+b) q = radialAct s a (radialAct s b q)
    simp [radialAct,s.act_add]

theorem radialAct_cont (s : Splitting v) :
    Continuous fun p : T × Punctured v => radialAct s p.1 p.2 := by
  have hc := (radialProduct v).continuous.comp
    (show Continuous (Prod.snd : T × Punctured v → Punctured v) from continuous_snd)
  exact (radialProduct v).symm.continuous.comp
    (hc.fst.prodMk (s.act_cont.comp (continuous_fst.prodMk hc.snd)))

theorem radialAct_effective [Nonempty ι] (s : Splitting v) (h : ∀ i, (v i).2.2 = 1)
    {a b : T} (e : ∀ q : Punctured v, radialAct s a q = radialAct s b q) : a = b := by
  apply s.effective h
  intro z
  have he := e ((radialProduct v).symm (⟨1,show (0 : ℝ) < 1 from zero_lt_one⟩,z))
  rw [radialAct_apply,radialAct_apply] at he
  exact congrArg Prod.snd ((radialProduct v).symm.injective he)

theorem radial_monomial (e : Punctured v ≃ₜ target v)
    (he : ∀ x : coneShell v, (e (Quotient.mk (Setoid.ker (coneProjection v)) x)).val =
      mono v x.val) (r : Radius) (z : shell v) :
    (e ((radialProduct v).symm (r,π v z))).val = mono v (stretch r.val z.val) := by
  have hd : (radialProduct v).symm (r,π v z) =
      Quotient.mk (Setoid.ker (coneProjection v)) (inflate v (r,z)) := by
    apply (radialProduct v).injective
    rw [Homeomorph.apply_symm_apply]
    change (r,π v z) = coneProjection v (inflate v (r,z))
    rw [coneProjection,radius_inflate,normalize_inflate]
  rw [hd,he]
  rfl

/-- Any homeomorphism with the specified monomial formula intertwines the two
independently defined actions, even on strata with vanishing coordinates. -/
theorem intertwines (s : Splitting v) (e : Punctured v ≃ₜ target v)
    (he : ∀ x : coneShell v, (e (Quotient.mk (Setoid.ker (coneProjection v)) x)).val =
      mono v x.val) (t : T) (q : Punctured v) :
    e (radialAct s t q) = twist t (e q) := by
  obtain ⟨⟨r,z⟩,rfl⟩ := (radialProduct v).symm.surjective q
  obtain ⟨x,rfl⟩ := (π_open v).surjective z
  have hs : s.act t (π v x) = π v (rotate v (s.lift t) x) := by
    simpa only [s.proj] using s.lifted (s.lift t) x
  rw [radialAct_apply,hs]
  apply Subtype.ext
  funext m
  change (e _).val m = chi t m.val * (e _).val m
  rw [radial_monomial e he,radial_monomial e he]
  have hr : stretch r.val (rotate v (s.lift t) x).val =
      (fun k => exp (s.lift t k) * stretch r.val x.val k) := by
    funext k
    exact mul_left_comm _ _ _
  rw [hr,phase_monomial,s.proj]

def EquivariantBridge (s : Splitting v) : Prop :=
  ∃ e : Punctured v ≃ₜ target v,
    (∀ x : coneShell v, (e (Quotient.mk (Setoid.ker (coneProjection v)) x)).val =
      mono v x.val) ∧
    (∀ t q, e (radialAct s t q) = twist t (e q)) ∧
    Continuous (fun z : T × Punctured v => radialAct s z.1 z.2) ∧
    Continuous (fun z : T × target v => twist z.1 z.2) ∧
    (∀ t u : T, (∀ q, radialAct s t q = radialAct s u q) → t = u) ∧
    (∀ t u : T, (∀ y : target v, twist t y = twist u y) → t = u)

theorem equivariant [Nonempty ι] (s : Splitting v) (h : ∀ i, (v i).2.2 = 1)
    (hb : Bridge v) : EquivariantBridge s := by
  obtain ⟨e,he⟩ := hb
  refine ⟨e,he,intertwines s e he,radialAct_cont s,twist_cont v,
    fun _ _ => radialAct_effective s h,?_⟩
  intro t u heq
  apply radialAct_effective s h
  intro q
  apply e.injective
  rw [intertwines s e he,intertwines s e he,heq]

theorem equivariantP : EquivariantBridge pentagon :=
  equivariant pentagon PentagonToric.height_one bridgeP

theorem equivariantH : EquivariantBridge hexagon :=
  equivariant hexagon HexagonToric.height_one bridgeH

#print axioms characterAction
#print axioms quotientAction
#print axioms twistPoint_single
#print axioms phase_monomial
#print axioms intertwines
#print axioms equivariantP
#print axioms equivariantH
end PolarVolumes.Moment

