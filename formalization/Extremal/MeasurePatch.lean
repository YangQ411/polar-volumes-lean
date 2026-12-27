import Extremal.MeasureFrame
noncomputable section
namespace Extremal.Mass
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Module Geo Geo.Transport Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold Matrix
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 70000
set_option maxRecDepth 3500
open P2B P3A

open P3

def ce : P6.Dual ≃L[ℝ] E 3 := by
  let c : P6.Dual →ₗ[ℝ] E 3 := ⟨⟨coords,by intros; rfl⟩,by intros; rfl⟩
  have hs : Function.Surjective c := by
    intro y
    refine ⟨∑ i, y i • ContinuousLinearMap.proj i,?_⟩
    funext i
    change (∑ j, y j • (ContinuousLinearMap.proj j : P6.Dual)) (Pi.single i 1) = y i
    simp [sum_apply,Pi.single_apply]
  exact (LinearEquiv.ofBijective c ⟨coordinates_ext,hs⟩).toContinuousLinearEquiv

def openPart (W : Finset (Z 3)) := ce '' (strict W \ {0})

theorem openPart_open (W : Finset (Z 3)) : IsOpen (openPart W) :=
  ce.toHomeomorph.isOpenMap _ ((open_strict W).sdiff isClosed_singleton)

theorem openPart_ae (W : Finset (Z 3)) (pr : ∀ n ∈ W, Primitive n) :
    openPart W =ᵐ[volume] (ce '' {v | positive W v}) := by
  have hn : ∀ᵐ y : E 3, ∀ n : W, ce.symm y (ivec n.val) ≠ 0 := by
    rw [ae_all_iff]
    intro n
    let F : E 3 →ₗ[ℝ] ℝ := ((ContinuousLinearMap.apply ℝ ℝ (ivec n.val)).comp
      ce.symm.toContinuousLinearMap).toLinearMap
    have ne : F.ker ≠ ⊤ := by
      intro e
      have hh := primitive_nonzero (pr _ n.prop)
      apply hh
      funext i
      have mem : ce ((ContinuousLinearMap.proj i) : P6.Dual) ∈ F.ker := by rw [e]; trivial
      change ce.symm (ce ((ContinuousLinearMap.proj i) : P6.Dual)) (ivec n.val) = 0 at mem
      rw [ce.symm_apply_apply] at mem
      exact mem
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume F.ker ne
  have he : ∀ᵐ y : E 3, y ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hn,he] with y hy h0
  have mem (S : Set P6.Dual) : y ∈ ce '' S ↔ ce.symm y ∈ S := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      rwa [ce.symm_apply_apply]
    · exact fun hs => ⟨ce.symm y, hs, ce.apply_symm_apply _⟩
  rw [openPart,mem,mem]
  refine ⟨fun h n hn => (h.1 n hn).le,fun h => ⟨?_,?_⟩⟩
  · exact fun n hn => lt_of_le_of_ne (h n hn) (hy ⟨n,hn⟩).symm
  · exact fun e => h0 (ce.symm.injective ((show ce.symm y = 0 from e).trans (map_zero _).symm))

def box : Set (E 3) := univ.pi (fun _ => Ioc (-π) π)

theorem measurable_box : MeasurableSet box :=
  MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ioc)

theorem box_vol : volume box = ENNReal.ofReal ((2*π)^3) := by
  rw [box,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ioc,sub_neg_eq_add,← two_mul,ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * π)]

theorem box_inj : InjOn expV box := by
  intro x hx y hy he
  funext i
  exact Circle.exp_injOn_Ioc (by linarith) (hx i trivial) (hy i trivial) (congrFun he i)

theorem box_surj (t : T) : ∃ θ ∈ box, expV θ = t := by
  choose θ mem he using fun i => Circle.surjOn_exp_neg_pi_pi (mem_univ (t i))
  exact ⟨θ,fun i _ => mem i,funext he⟩

def pos : U →L[ℝ] E 3 := (ContinuousLinearMap.fst ℝ (E 3) (E 3)).comp sep.symm.toContinuousLinearMap
def ang : U →L[ℝ] E 3 := (ContinuousLinearMap.snd ℝ (E 3) (E 3)).comp sep.symm.toContinuousLinearMap
@[simp] theorem pos_sep (u : Y) : pos (sep u) = u.1 := congrArg Prod.fst (sep.symm_apply_apply _)
@[simp] theorem ang_sep (u : Y) : ang (sep u) = u.2 := congrArg Prod.snd (sep.symm_apply_apply _)
theorem sep_pair (u : U) : sep (pos u,ang u) = u := sep.apply_symm_apply _

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace U X] [MulAction T X]
  {μ : X → P6.Dual} {O : Set (E 3)} {W : Finset (Z 3)}

def param (σ : E 3 → X) (z : U) := expV (ang z) • σ (pos z)

omit [TopologicalSpace X] [ChartedSpace U X] in
theorem param_spin (σ : E 3 → X) (z : U) (t : ℝ) (u : E 3) :
    param σ (z + t • sep (0,u)) = P2B.orbit u t • param σ z := by
  have eq : expV (ang z + t • u) = P2B.orbit u t * expV (ang z) := by
    funext i
    change Circle.exp (ang z i + t * u i) = Circle.exp (t * u i) * Circle.exp (ang z i)
    rw [Circle.exp_add,mul_comm]
  simp [param,eq,mul_smul]

theorem param_smooth (hs : Joint X U) (σ : E 3 → X)
    (smooth : ∀ y ∈ O, ContMDiffAt 𝓘(ℝ,E 3) 𝓘(ℝ,U) ∞ σ y)
    (z : U) (hz : pos z ∈ O) :
    ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,U) ∞ (param σ) z := by
  have da : ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,E 3) ∞ ang z := ang.contDiff.contMDiff z
  have dp : ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,E 3) ∞ pos z := pos.contDiff.contMDiff z
  have df : ContMDiffAt 𝓘(ℝ,U) (𝓘(ℝ,E 3).prod 𝓘(ℝ,U)) ∞
      (fun w => (ang w,σ (pos w))) z := da.prodMk ((smooth _ hz).comp z dp)
  exact (hs (ang z,σ (pos z))).comp z (f := fun w => (ang w,σ (pos w))) df

omit [TopologicalSpace X] [ChartedSpace U X] in
theorem param_val (σ : E 3 → X)
    (sectionEq : ∀ y ∈ O, coords (μ (σ y)) = y)
    (inv : ∀ (t : T) x, μ (t • x) = μ x)
    (z : U) (hz : pos z ∈ O) : coords (μ (param σ z)) = pos z := by
  rw [param,inv,sectionEq _ hz]

omit [TopologicalSpace X] [ChartedSpace U X] in
theorem param_bij (σ : E 3 → X)
    (sectionEq : ∀ y ∈ O, coords (μ (σ y)) = y)
    (inv : ∀ (t : T) x, μ (t • x) = μ x)
    (fiber : ∀ x, μ ⁻¹' {μ x} = range (fun t : T => t • x))
    (free : ∀ y ∈ O, MulAction.stabilizer T (σ y) = ⊥)
    (S : Set (E 3)) (sub : S ⊆ O) :
    BijOn (param σ) (sep '' (S ×ˢ box)) ((coords ∘ μ) ⁻¹' S) := by
  have hz (z) (h : z ∈ sep '' (S ×ˢ box)) : pos z ∈ S ∧ ang z ∈ box := by
    obtain ⟨p,hp,rfl⟩ := h
    simpa only [pos_sep,ang_sep] using (show pos (sep p) ∈ S ∧ ang (sep p) ∈ box by
      rw [pos_sep,ang_sep]; exact hp)
  have hv (z) (h : z ∈ sep '' (S ×ˢ box)) :=
    param_val σ sectionEq inv z (sub (hz z h).1)
  refine ⟨fun z h => by change coords (μ (param σ z)) ∈ S; rw [hv z h]; exact (hz z h).1,?_,?_⟩
  · intro z h w hw he
    have hs := (hv z h).symm.trans ((congrArg (coords ∘ μ) he).trans (hv w hw))
    unfold param at he
    rw [hs] at he
    have hg : (expV (ang w))⁻¹ * expV (ang z) ∈ MulAction.stabilizer T (σ (pos w)) := by
      rw [MulAction.mem_stabilizer_iff,mul_smul,he,inv_smul_smul]
    rw [free _ (sub (hz w hw).1),Subgroup.mem_bot,inv_mul_eq_one] at hg
    have eq := box_inj (hz w hw).2 (hz z h).2 hg
    exact sep.symm.injective (Prod.ext hs eq.symm)
  · intro x hx
    let y := coords (μ x)
    have hy : y ∈ S := hx
    have hm : μ x = μ (σ y) := coordinates_ext (sectionEq y (sub hy)).symm
    have hf : x ∈ μ ⁻¹' {μ (σ y)} := hm
    rw [fiber] at hf
    obtain ⟨t,ht⟩ := hf
    obtain ⟨θ,hθ,rfl⟩ := box_surj t
    refine ⟨sep (y,θ),⟨(y,θ),⟨hy,hθ⟩,rfl⟩,?_⟩
    rw [param,pos_sep,ang_sep]; exact ht
end

section
variable {X K : Type} [TopologicalSpace X] [ChartedSpace U X] [MulAction T X]
  {b : E 3} {r : X → ℝ} (q : Reference U X K U b r)
  {R : U → X} {z : U} (i : K) (hp : R z ∈ (q.w i).c.source)

include hp in
theorem coupling
    (diff : DifferentiableAt ℝ ((q.w i).c ∘ R) z)
    (near : ∀ᶠ w in 𝓝 z, R w ∈ (q.w i).c.source)
    (val : ∀ᶠ w in 𝓝 z, coords (q.moment (R w)) = pos w)
    (spin : ∀ t : ℝ, ∀ u : E 3, R (z + t • sep (0,u)) = P2B.orbit u t • R z)
    (k : Fin 3) (v : U) :
    let L := fderiv ℝ ((q.w i).c ∘ R) z
    (q.P i).form ((q.w i).c (R z)) (L (enum (.inr k))) (L v) = -pos v k := by
  let e := q.w i
  let F := e.c ∘ R
  let L := fderiv ℝ F z
  let u : E 3 := Pi.single k 1
  have velocity : L (enum (.inr k)) = e.speed (F z) u := by
    rw [enumR]
    have dv : HasDerivAt (fun t : ℝ => z + t • sep (0,u)) (sep (0,u)) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (sep (0,u))).const_add z
    have df : HasFDerivAt F L (z + (0:ℝ) • sep (0,u)) := by
      rw [zero_smul,add_zero]
      exact diff.hasFDerivAt
    apply (df.comp_hasDerivAt 0 dv).unique
    exact (e.velocity hp q.joint u).congr_of_eventuallyEq (Eventually.of_forall
      fun t => congrArg e.c (spin t u))
  have self (v) : e.D e (R z) v = v := by
    have he : e.c ∘ e.c.symm =ᶠ[𝓝 (e.c (R z))] id := by
      filter_upwards [e.c.open_target.mem_nhds (e.c.map_source hp)] with y hy
      exact e.c.right_inv hy
    rw [Window.D,he.fderiv_eq,fderiv_id]
    rfl
  have ht : (q.P i).form (F z) (L (enum (.inr k))) (L v) =
      (q.fields e).form (F z) (e.speed (F z) u) (L v) := by
    rw [velocity]
    have ch := (q.change e hp i hp).form (e.speed (F z) u) (L v)
    rwa [show q.w i = e by rfl,self,self] at ch
  have hd : HasFDerivAt (fun y => q.moment (e.c.symm y) u)
      (-(q.fields e).form (F z) (e.speed (F z) u)) (F z) :=
    ((q.data e _ hp).localMoment u u).2.2.1.congr_of_eventuallyEq (q.germ e hp u).symm
  let D : U →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp pos
  have dc : HasFDerivAt ((fun y => q.moment (e.c.symm y) u) ∘ F) D z := by
    apply D.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [near,val] with w hw he
    change q.moment (e.c.symm (e.c (R w))) u = pos w k
    rw [e.c.left_inv hw]
    exact congrFun he k
  have eq := DFunLike.congr_fun ((hd.comp z diff.hasFDerivAt).unique dc) v
  change -(q.fields e).form (F z) (e.speed (F z) u) (L v) = pos v k at eq
  exact ht.trans (neg_eq_iff_eq_neg.mp eq)

end

variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)

include h in
theorem pair_smooth (f : E 3 → ℝ) (l : E 3 → M) (y : E 3)
    (hf : ContDiffAt ℝ ∞ f y)
    (hl : ContMDiffAt 𝓘(ℝ,E 3) 𝓘(ℝ,Coord) ∞ l y) :
    let _ := h.charts (ContinuousLinearEquiv.refl ℝ U)
    ContMDiffAt 𝓘(ℝ,E 3) 𝓘(ℝ,U) ∞ (fun z => (f z,l z)) y := by
  let L := ContinuousLinearEquiv.refl ℝ U
  let _ := h.charts L
  let _ := h.manifold
  let i := h.idx (l y)
  let φ := fun z => (f z,l z)
  have hi : φ y ∈ (A D i).source := h.idx_cone (φ y)
  have d := (((h.fw L i).contMDiffAt ((A D i).open_source.mem_nhds
    (h.idx_cone (0,l y)))).comp (l y) (h.inclusion L (l y))).comp y hl
  have de : ContMDiffAt 𝓘(ℝ,E 3) 𝓘(ℝ,U) ∞ ((A D i) ∘ φ) y :=
    (contMDiffAt_prod_module_iff _).mpr ⟨hf.exp.contMDiffAt,(contMDiffAt_prod_module_iff _).mp d |>.2⟩
  have inv := ((h.bw L i).contMDiffAt ((A D i).open_target.mem_nhds
    ((A D i).map_source hi))).comp y de
  dsimp only
  apply inv.congr_of_eventuallyEq
  filter_upwards [(hf.continuousAt.prodMk hl.continuousAt)
    ((A D i).open_source.mem_nhds hi)] with z hz
  exact ((A D i).left_inv hz).symm

theorem local_section (W : Finset (Z 3)) :
    let _ := h.action
    let _ := h.coneAction
    let _ := h.charts (ContinuousLinearEquiv.refl ℝ U)
    Geometry (h.μ d) b W → ∀ y ∈ openPart W,
    ∃ O : Set (E 3), IsOpen O ∧ y ∈ O ∧
      ∃ σ : E 3 → ℝ × M, ∀ z ∈ O, ContMDiffAt 𝓘(ℝ,E 3) 𝓘(ℝ,U) ∞ σ z ∧
        coords (h.μ d (σ z)) = z ∧ MulAction.stabilizer T (σ z) = ⊥ := by
  let _ := h.action
  let _ := h.coneAction
  let _ := h.charts (ContinuousLinearEquiv.refl ℝ U)
  let _ := h.coneContinuous
  dsimp only
  intro H y hy
  let t := fun z => 2 * ce.symm z b
  let w := fun z => normalizeAt b (ce.symm z)
  have read (z) (hz : z ∈ openPart W) :
      0 < t z ∧ w z ∈ range (h.μ d ∘ inclusion) ∧ actives W (ce.symm z) = ∅ ∧
      ∃ x : ℝ × M, h.μ d x = ce.symm z ∧ (h.μ d ∘ inclusion) x.2 = w z := by
    obtain ⟨v,⟨hv,hne⟩,rfl⟩ := hz
    unfold w t
    rw [ce.symm_apply_apply]
    obtain ⟨x,hx⟩ := (readOrbit H.out.link H.out.radial).2 v (fun n hn => (hv n hn).le) hne
    refine ⟨mul_pos two_pos hx.pos,⟨x.2,hx.normalized⟩,?_,x,hx.value,hx.normalized⟩
    apply Finset.eq_empty_of_forall_notMem
    exact fun n hn => (hv n (mem_actives.mp hn).1).ne' (mem_actives.mp hn).2
  obtain ⟨t0,_,empty,x,hx,hx'⟩ := read y hy
  have hzero : actives W (h.μ d (inclusion x.2)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hn,h0⟩ := mem_actives.mp hn
    apply Finset.notMem_empty n
    rw [← empty,← hx,H.out.radial.hom]
    exact mem_actives.mpr ⟨hn,by
      change radius x ^ 2 * h.μ d (inclusion x.2) (ivec n) = 0
      rw [h0,mul_zero]⟩
  obtain ⟨p⟩ := H.out.products _ hzero
  have ct : ContDiff ℝ ∞ t := by
    unfold t
    fun_prop
  have cw (z) (hz : 0 < t z) : ContDiffAt ℝ ∞ w z :=
    (ct.contDiffAt.inv hz.ne').smul ce.symm.contDiff.contDiffAt
  obtain ⟨O,sub,op,yO⟩ := mem_nhds_iff.mp (inter_mem ((openPart_open W).mem_nhds hy)
    ((cw y t0).continuousAt (p.op.mem_nhds (show w y ∈ p.O by rw [← hx']; exact p.center))))
  let f := fun z => Real.log (Real.sqrt (t z))
  let l := p.sectionMap ∘ w
  let σ := fun z => (f z,l z)
  refine ⟨O,op,yO,σ,fun z hz => ?_⟩
  obtain ⟨hz',hw⟩ := sub hz
  obtain ⟨tp,mem,em,_⟩ := read z hz'
  have eq : (h.μ d ∘ inclusion) (l z) = w z := (p.section_at _ hw mem).2
  have hm : h.μ d (σ z) = ce.symm z := by
    rw [H.out.radial.hom]
    change Real.exp (f z) ^ 2 • ((h.μ d ∘ inclusion) (l z)) = _
    rw [eq,show Real.exp (f z) = Real.sqrt (t z) from Real.exp_log (Real.sqrt_pos.mpr tp),
      Real.sq_sqrt tp.le]
    exact smul_inv_smul₀ tp.ne' _
  refine ⟨pair_smooth h f l z ?_ ?_,?_,?_⟩
  · exact (ct.contDiffAt.sqrt tp.ne').log (Real.sqrt_pos.mpr tp).ne'
  · exact (p.section_smooth.contMDiffAt (p.op.mem_nhds hw)).comp z (cw z tp).contMDiffAt
  · rw [hm]; exact ce.apply_symm_apply _
  · have h0 : actives W (h.μ d (inclusion (l z))) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨hn,h0⟩ := mem_actives.mp hn
      apply Finset.notMem_empty n
      rw [← em,← hm,H.out.radial.hom]
      exact mem_actives.mpr ⟨hn,by
        change radius (σ z) ^ 2 * h.μ d (inclusion (l z)) (ivec n) = 0
        rw [h0,mul_zero]⟩
    have he := (H.out.link.groups (l z)).free.mp h0
    apply eq_bot_iff.mpr
    intro u hu
    rw [← he]
    exact congrArg Prod.snd (show u • σ z = σ z from hu)

include h d in
theorem jacobian (O : Set (E 3)) (ho : IsOpen O)
    (σ : E 3 → ℝ × M) (val : ∀ y ∈ O, coords (h.μ d (σ y)) = y) :
    let _ := h.coneAction
    let _ := h.charts (ContinuousLinearEquiv.refl ℝ U)
    (∀ t : T, ∀ x, h.μ d (t • x) = h.μ d x) →
    (∀ y ∈ O, ContMDiffAt 𝓘(ℝ,E 3) 𝓘(ℝ,U) ∞ σ y) →
    ∀ i z, pos z ∈ O → param σ z ∈ (A D i).source →
      DifferentiableAt ℝ ((A D i) ∘ param σ) z ∧
      ENNReal.ofReal |(fderiv ℝ ((A D i) ∘ param σ) z).det| *
        cden (g i) (A D i (param σ z)) = 1 := by
  let _ := h.coneAction
  let B := ContinuousLinearEquiv.refl ℝ U
  let _ := h.charts B
  let q := h.canonical d B
  dsimp only
  intro inv sm i z hz hp
  have dR := param_smooth q.joint σ sm z hz
  have df := (((h.fw B i).contMDiffAt ((A D i).open_source.mem_nhds hp)).comp z dR)
  have diff := (contMDiffAt_iff_contDiffAt.mp df).differentiableAt (by simp)
  refine ⟨diff,?_⟩
  have cp := coupling q i (R:=param σ) (z:=z) hp diff
    (dR.continuousAt ((A D i).open_source.mem_nhds hp))
    (by
      filter_upwards [pos.continuous.continuousAt (ho.mem_nhds hz)] with w hw
      exact param_val σ val inv w hw)
    (param_spin σ z)
  let p := param σ z
  let y := A D i p
  let J0 := (q.P i).J y
  have law := q.laws i p hp
  have sk : ∀ u v, (q.P i).form y u v = -(q.P i).form y v u := by
    intro u v
    have he := law.iso u (J0 v)
    rw [show (q.P i).J ((q.w i).c p) (J0 v) = -v from law.sq v,
      map_neg,law.sym u (J0 v)] at he
    exact neg_eq_iff_eq_neg.mp he
  refine volumeFactor (g i) y (Real.exp_pos p.1)
    (h.volume.positiveWeight i ((Vol.chart D i).map_source hp.2)) J0 _ law.sq sk ?_ ?_
  · intro k j
    have hv := cp k (enum (.inl j))
    have e : pos (enum (.inl j)) k = if j = k then 1 else 0 := by
      rw [enumL,pos_sep]
      simp [Pi.single_apply,eq_comm]
    rw [e] at hv
    exact hv
  intro k j
  have hv := cp k (enum (.inr j))
  have e : pos (enum (.inr j)) k = 0 := by rw [enumR,pos_sep];rfl
  rw [e,neg_zero] at hv
  exact hv

include h in
theorem chart_change (B : Set (ℝ × M)) (V : Set U)
    (hB : MeasurableSet B) (hV : MeasurableSet V)
    (R : U → ℝ × M) (bij : BijOn R V B) (cont : ContinuousOn R V)
    (jac : ∀ i z, z ∈ V → R z ∈ (A D i).source →
      DifferentiableAt ℝ ((A D i) ∘ R) z ∧
      ENNReal.ofReal |(fderiv ℝ ((A D i) ∘ R) z).det| * cden (g i) (A D i (R z)) = 1) :
    cm ν B = volume V := by
  let _ := h.inhabited
  let _ := h.t2
  let _ := h.count
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  rcases B.eq_empty_or_nonempty with eq|ne
  · have ev : V = ∅ := eq_empty_of_forall_notMem (fun z hz => by
      have hx := bij.mapsTo hz
      rw [eq] at hx
      exact hx)
    rw [eq,measure_empty,ev,measure_empty]
  obtain ⟨S,hS,hd,hU,hs⟩ := refineOpen (fun i => (A D i).source)
    (fun i => (A D i).open_source) B hB ne (fun x _ => ⟨_,h.idx_cone x⟩)
  let T := fun j => V ∩ R ⁻¹' S j
  have ht (j) : MeasurableSet (T j) := by
    obtain ⟨x⟩ := ‹Nonempty M›
    let G := V.piecewise R (fun _ => (0,x))
    have mg : Measurable G := cont.measurable_piecewise continuousOn_const hV
    have eq : T j = V ∩ G ⁻¹' S j := by
      ext y
      by_cases hy : y ∈ V <;> simp [G,T,hy]
    rw [eq]
    exact hV.inter (mg (hS j))
  have td : Pairwise (fun n m => Disjoint (T n) (T m)) := fun _ _ hn =>
    ((hd hn).preimage R).mono inter_subset_right inter_subset_right
  have tu : ⋃ j, T j = V := by
    simp only [T,← inter_iUnion,← preimage_iUnion,hU]
    exact inter_eq_self_of_subset_left bij.mapsTo
  rw [← hU,measure_iUnion hd hS,← tu,measure_iUnion td ht]
  apply tsum_congr
  intro j
  obtain ⟨i,hi⟩ := hs j
  have ap : (A D i ∘ R) '' T j = A D i '' S j := by
    rw [image_comp,show R '' T j = S j from ?_]
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) (fun x hx => ?_)
    obtain ⟨z,hz,rfl⟩ := bij.surjOn (show x ∈ B by rw [← hU]; exact mem_iUnion.mpr ⟨j,hx⟩)
    exact ⟨z,⟨hz,hx⟩,rfl⟩
  have inj : InjOn (A D i ∘ R) (T j) := fun _ hx _ hy he =>
    bij.injOn hx.1 hy.1 ((A D i).injOn (hi hx.2) (hi hy.2) he)
  rw [radial h i (hS j) hi,← ap]
  erw [lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (f' := fderiv ℝ (A D i ∘ R)) (volume.prod (volume.prod volume)) (ht j)
    (fun z hz => (jac i z hz.1 (hi hz.2)).1.hasFDerivAt.hasFDerivWithinAt) inj]
  exact (setLIntegral_congr_fun (g := fun _ => 1) (ht j) (fun z hz =>
    (jac i z hz.1 (hi hz.2)).2)).trans (by simp; rfl)

end Extremal.Mass
