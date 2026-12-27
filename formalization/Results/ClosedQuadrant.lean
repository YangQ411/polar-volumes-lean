import Results.CompactCriterion
noncomputable section
namespace PolarVolumes.Transverse.Label.Frame
open Area GoodCone Set Filter Topology
open PentagonToric (Vec)
open scoped ContDiff
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
variable (U : Frame v F z)

def coord (x : Plane) := U.A.symm (x-U.q)
lemma back (x : Plane) : U.y (U.coord x) = x := by simp [y,coord]

lemma injB : Function.Injective U.B := by
  intro x y he
  have e (d : Plane) : dot x d = dot y d := by
    have a := U.dual x (U.A.symm d)
    rw [he,U.dual] at a
    simpa using a.symm
  exact plane_ext (by simpa [dot] using e ![1,0]) (by simpa [dot] using e ![0,1])

def divisor (x : Plane) : ℝ := ∏ j, (ℓ v z x j) ^ (ℓ v z U.q j)
def lower (k : Plane → Plane) (x r : Plane) : ℝ :=
  Real.exp ((∑ j, (ℓ v z x j - ℓ v z U.q j)) + entropy v z x + dot (k x) (x-U.q) -
    dot r (U.coord x))

variable (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
include hh
lemma lower_bound (k : Plane → Plane) (x r : Plane) (hx : x ∈ interior (body v z))
    (hr : ∀ i, 0 < r i) (e : U.B (G v F z k x) = fun i => Real.log (r i)) :
    U.lower k x r ≤ U.divisor x := by
  have ht (i) : 0 < U.coord x i := by
    have h := U.labels (U.coord x) i
    change ℓ v z (U.y (U.coord x)) (U.i i) = _ at h
    rw [U.back] at h
    rw [← h]
    exact signs v F z hh hx _
  have he : dot (G v F z k x) (x-U.q) ≤ dot r (U.coord x) := by
    have hj := U.dual (G v F z k x) (U.coord x)
    rw [e,show U.A (U.coord x) = x-U.q by simp [coord]] at hj
    rw [← hj]
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.log_le_self (hr 0).le) (ht 0).le)
      (mul_le_mul_of_nonneg_right (Real.log_le_self (hr 1).le) (ht 1).le)
  have hG : dot (G v F z k x) (x-U.q) =
      (∑ j, (ℓ v z x j - ℓ v z U.q j)) + entropy v z x -
      (∑ j, Real.log (ℓ v z x j) * ℓ v z U.q j) + dot (k x) (x-U.q) := by
    rw [show dot (G v F z k x) (x-U.q) = cotL (G v F z k x) (x-U.q) from rfl,
      G,map_add,map_sum,add_apply,sum_apply,entropy,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_apply,smul_eq_mul]
    have ej : cotL (normal F z j) (x-U.q) = ℓ v z x j - ℓ v z U.q j := by
      rw [affine v F z hh,affine v F z hh]
      change dot (normal F z j) (x-U.q) = _
      simp [dot]
      ring
    rw [ej]
    ring
  have d : U.divisor x = Real.exp (∑ j, Real.log (ℓ v z x j) * ℓ v z U.q j) := by
    rw [divisor,Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => Real.rpow_def_of_pos (signs v F z hh hx i) _
  rw [lower,d,Real.exp_le_exp]
  linarith

lemma closed_limit (k : Plane → Plane) {x r : Plane} (hx : x ∈ body v z)
    (h0 : U.q ∈ body v z) (hrest : ∀ i ∈ U.rest, 0 < ℓ v z U.q i)
    (hk : ContDiffAt ℝ ∞ k x) (w u : ℕ → Plane)
    (hw : Tendsto w atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 r))
    (hi : ∀ n, w n ∈ interior (body v z)) (hp : ∀ n i, 0 < u n i)
    (e : ∀ n, U.B (G v F z k (w n)) = fun i => Real.log (u n i)) :
    U.inactive (U.coord x) ∧ Corner.radial (U.residual k) (U.coord x) = r := by
  have cl (j) : Continuous (fun y => ℓ v z y j) := by
    simp_rw [affine v F z hh]
    unfold dot
    fun_prop
  have cd : Continuous U.divisor := by
    apply continuous_finsetProd
    intro i _
    exact (Real.continuous_rpow_const (show 0 ≤ ℓ v z U.q i from mul_nonneg (by norm_num) (h0 i))).comp (cl i)
  have hc : Continuous U.coord := by unfold coord; fun_prop
  have hL : Tendsto (fun n => U.lower k (w n) (u n)) atTop (𝓝 (U.lower k x r)) := by
    have cs : Continuous (fun y => ∑ j, (ℓ v z y j - ℓ v z U.q j)) :=
      continuous_finsetSum _ (fun j _ => (cl j).sub continuous_const)
    have hd {a b : ℕ → Plane} {p q} (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q)) :
        Tendsto (fun n => dot (a n) (b n)) atTop (𝓝 (dot p q)) :=
      ((tendsto_pi_nhds.mp ha 0).mul (tendsto_pi_nhds.mp hb 0)).add
        ((tendsto_pi_nhds.mp ha 1).mul (tendsto_pi_nhds.mp hb 1))
    exact ((((cs.continuousAt.tendsto.comp hw).add ((continuous v z).continuousAt.tendsto.comp hw)).add
      (hd (hk.continuousAt.tendsto.comp hw) (hw.sub tendsto_const_nhds))).sub
        (hd hu (hc.continuousAt.tendsto.comp hw))).rexp
  have pos : 0 < U.divisor x :=
    lt_of_lt_of_le (Real.exp_pos _) (le_of_tendsto_of_tendsto hL (cd.continuousAt.tendsto.comp hw)
      (Eventually.of_forall fun n => U.lower_bound hh k _ _ (hi n) (hp n) (e n)))
  have ha : U.inactive (U.coord x) := by
    intro i h
    rw [U.back]
    refine lt_of_le_of_ne (mul_nonneg (by norm_num) (hx i)) ?_
    intro he
    have he' : ℓ v z x i = 0 := he.symm
    exact pos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he',Real.zero_rpow (hrest i h).ne']))
  refine ⟨ha,?_⟩
  have hs := U.smooth (k := k) ha (by rw [U.back]; exact hk)
  apply tendsto_nhds_unique ((Corner.radial_smooth _ hs).continuousAt.tendsto.comp
    (hc.continuousAt.tendsto.comp hw))
  apply hu.congr'
  refine Eventually.of_forall fun n => ?_
  have E := U.relation k (U.coord (w n))
  rw [U.back,e n] at E
  ext i
  have h : 0 < U.coord (w n) i := by
    have m := U.labels (U.coord (w n)) i
    change ℓ v z (U.y _) _ = _ at m
    rw [U.back] at m
    rw [← m]
    exact signs v F z hh (hi n) _
  have a := congrArg (fun f : Plane => f i) E
  change 1 + Real.log _ + _ = Real.log _ at a
  change u n i = U.coord (w n) i * Real.exp _
  conv_lhs => rw [← Real.exp_log (hp n i),← a]
  rw [show 1 + Real.log (U.coord (w n) i) + U.residual k (U.coord (w n)) i =
    Real.log (U.coord (w n) i) + (1+U.residual k (U.coord (w n)) i) by ring,
    Real.exp_add,Real.exp_log h]
  rfl

variable [Nonempty ι]
theorem quadrant (height : ∀ i, (v i).2.2 = 1) (d : Data v F z) (hz : z ∈ interior F.body)
    (h0 : U.q ∈ body v z) (hrest : ∀ i ∈ U.rest, 0 < ℓ v z U.q i)
    (r : Plane) (hr : ∀ i, 0 ≤ r i) :
    ∃ t : Plane, U.y t ∈ body v z ∧ U.inactive t ∧ Corner.radial (U.residual d.k) t = r := by
  let u := fun (n : ℕ) (i : Fin 2) => r i + 1/((n:ℝ)+1)
  have hp (n i) : 0 < u n i := add_pos_of_nonneg_of_pos (hr i) (by positivity)
  have hu : Tendsto u atTop (𝓝 r) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [u] using (tendsto_const_nhds (x := r i) |>.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hb : Function.Surjective U.B :=
    (LinearMap.injective_iff_surjective (f := U.B.toLinearMap)).mp U.injB
  have h (n) : ∃ y ∈ interior (body v z),
      U.B (G v F z d.k y) = fun i => Real.log (u n i) := by
    obtain ⟨a,ha⟩ := hb (fun i => Real.log (u n i))
    obtain ⟨y,hy,he,_⟩ := (d.asDual hz hh height).reaches a
    change G v F z d.k y = a at he
    exact ⟨y,hy,by rw [he,ha]⟩
  choose w hw he using h
  obtain ⟨x,hx,φ,hφ,hw'⟩ := (compact F v hh z hz).tendsto_subseq
    (fun n => interior_subset (hw n))
  have a := U.closed_limit hh d.k hx h0 hrest (d.smooth x hx).self_of_nhds.2.1
    (w ∘ φ) (u ∘ φ) hw' (hu.comp hφ.tendsto_atTop) (fun n => hw _) (fun n => hp _) (fun n => he _)
  exact ⟨U.coord x,by rw [U.back]; exact hx,a⟩


omit hh [Nonempty ι] in
lemma decomposition (h : Plane → ℝ) (t : Plane) :
    entropy v z (U.y t) + h (U.y t) = Corner.entropy2 t + U.rem h t := by
  have a := congrArg (fun f : Plane => f 0)
    (U.split (fun i _ => ℓ v z (U.y t) i * Real.log (ℓ v z (U.y t) i)))
  simp only [Pi.add_apply,Finset.sum_apply,y,U.labels] at a
  unfold entropy rem y Corner.entropy2
  rw [a,add_assoc]

omit [Nonempty ι] in
lemma int_mem {t} (ht : ∀ i, 0 < t i) (hr : U.inactive t) :
    U.y t ∈ interior (body v z) := by
  rw [open_target F v hh z]
  intro i
  have hp : 0 < ℓ v z (U.y t) i := by
    by_cases hi : i ∈ U.rest
    · exact hr i hi
    by_cases h0 : i = U.i 0
    · rw [h0,y,U.labels]; exact ht _
    by_cases h1 : i = U.i 1
    · rw [h1,y,U.labels]; exact ht _
    classical
    let f : ι → ℝ := fun j => if j = i then 0 else 1
    have h := U.partition f
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show f i = 0 by simp [f]),
      Finset.prod_eq_one (fun j hj => show f j = 1 by
        simp [f,show j ≠ i from fun he => hi (he ▸ hj)])] at h
    simp [f,Ne.symm h0,Ne.symm h1] at h
  exact pos_of_mul_pos_right hp (by norm_num)

theorem extension (height : ∀ i, (v i).2.2 = 1) (d : Data v F z) (hz : z ∈ interior F.body)
    (h0 : U.q ∈ body v z) (hrest : ∀ i ∈ U.rest, 0 < ℓ v z U.q i)
    (r : Plane) (hr : ∀ i, 0 ≤ r i) :
    ∃ P : Plane → ℝ, ∀ᶠ w in 𝓝 r,
      ContDiffAt ℝ ∞ P w ∧ (∃ m : Plane, (∀ i, 0 < m i) ∧ HasFDerivAt P (cot m) w) ∧
      ((∀ i, 0 < w i) → ∀ x, U.B x = (fun j => Real.log (w j)) →
        P w = (d.asDual hz hh height).ψ x - dot x U.q) := by
  obtain ⟨t,ht,ha,e⟩ := U.quadrant hh height d hz h0 hrest r hr
  have hk (x) (hx : x ∈ body v z) := (d.smooth x hx).self_of_nhds.2.1
  have de := (regular_iff hh (fun y hy => (d.smooth y hy).self_of_nhds.1.continuousAt)
    hk).mpr d.equation
  obtain ⟨b,hb,hg⟩ := U.lift_near hh hk de t ht ha (d.smooth _ ht)
  rw [e] at hg
  have hb' := hb.self_of_nhds
  rw [e] at hb'
  have hi : ∀ᶠ s in 𝓝 t, U.inactive s := by
    unfold inactive
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro h
    have c : Continuous (fun w => ℓ v z (U.y w) i) := by unfold ℓ form lift dot y; fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (ha i h))
  have hh' : ∀ᶠ s in 𝓝 (b r), U.inactive s := by rw [hb']; exact hi
  refine ⟨Corner.potential (U.rem d.h) (U.residual d.k) ∘ b,?_⟩
  filter_upwards [hg,hg.self_of_nhds.2.1.continuousAt.eventually hh'] with w hw ha'
  obtain ⟨hw1,_,hw3,hw4,hw5,hw6,hw7⟩ := hw
  refine ⟨hw3,⟨_,hw7,hw6⟩,?_⟩
  intro hp x hx
  have hp' (i) : 0 < b w i := (hw4 i).2.1.mp (hp i)
  have E : U.B x = diagG (U.residual d.k) (b w) := by
    rw [hx]
    ext i
    have hw' : w i = b w i * Real.exp (1 + U.residual d.k (b w) i) :=
      (congrArg (fun f : Plane => f i) hw1).symm
    simp only [diagG,hw',Real.log_mul (hp' i).ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [U.relation] at E
  let D := d.asDual hz hh height
  have hx' : x = D.g (U.y (b w)) := U.injB E
  have hm : D.q x = U.y (b w) := by rw [hx',D.left _ (U.int_mem hh hp' ha')]
  rw [hw5 hp]
  change _ = dot x (D.q x) - D.u (D.q x) - _
  rw [hm,← hx,U.dual]
  change _ = dot x (U.y (b w)) - (entropy v z (U.y (b w)) + d.h (U.y (b w))) - _
  rw [U.decomposition]
  simp only [y,dot,Pi.add_apply]
  ring

#print axioms quadrant
#print axioms extension
end PolarVolumes.Transverse.Label.Frame
