import Results.CompactCone
import Results.FiniteTopology
import Results.FlowTransfer

noncomputable section
namespace PolarVolumes.Analytic.Section
open Moment Toric Set Area Comparison Patch Transfer
open PentagonToric (Vec)
open scoped ContDiff Classical Topology
variable {ι : Type} {v : ι → Vec} {b : Plane}

def level (Φ : target v → ℝ) : Set (target v) := {x | 2 * Φ x = 1}

theorem radial_character (b : Plane) (s : ℝ) (x : target v) (a : lattice v) :
    (radial b s x).val a = (Real.exp (s * frequency (direction b) a.val) : ℂ) * x.val a := by
  change χ (uniformize (radialLog b s)) a.val * x.val a = _
  congr 1
  simp only [χ,radial_formula,Complex.ofReal_exp,← Complex.exp_int_mul,← Complex.exp_add]
  congr 1
  unfold frequency
  push_cast
  ring

theorem radial_cont (v : ι → Vec) (b : Plane) :
    Continuous (fun z : ℝ × target v => radial b z.1 z.2) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro a
  simp only [Function.comp_def,radial_character]
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_fst.mul continuous_const))).mul
    ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd))

theorem radial_add (s t : ℝ) (x : target v) :
    radial b s (radial b t x) = radial b (s+t) x := by
  apply Subtype.ext
  funext a
  rw [radial_character,radial_character,radial_character,add_mul,Real.exp_add,
    Complex.ofReal_mul,mul_assoc]

theorem radial_zero (b : Plane) (x : target v) : radial b 0 x = x := by
  apply Subtype.ext
  funext a
  simp [radial_character]

theorem potential_cont [Fintype ι] (cov : Covering v) (Φ : target v → ℝ)
    (hs : ∀ P : Patch v, ∀ z ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) z) :
    Continuous Φ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨P,hx⟩ := cov x
  have ht : ContinuousAt P.read x := P.chart.continuousAt hx
  apply ((hs P _ hx).continuousAt.comp ht).congr
  filter_upwards [P.open_source.eventually_mem hx] with y hy
  simp only [Function.comp_apply,P.write_read y hy]

structure Data (b : Plane) (Φ : target v → ℝ) : Prop where
  pos : ∀ x, 0 < Φ x
  cont : Continuous Φ
  scales : ∀ s : ℝ, ∀ x, Φ (radial b s x) = Real.exp (2*s) * Φ x

variable {Φ : target v → ℝ}

def time (Φ : target v → ℝ) (x : target v) := Real.log (2 * Φ x) / 2

theorem time_cont (d : Data b Φ) : Continuous (time Φ) :=
  ((continuous_const.mul d.cont).log (fun x => (mul_pos (by norm_num) (d.pos x)).ne')).div_const _

theorem time_radial (d : Data b Φ) (s : ℝ) (x : target v) :
    time Φ (radial b s x) = s + time Φ x := by
  rw [time,time,d.scales,mul_left_comm,Real.log_mul (Real.exp_pos _).ne'
    (mul_pos (by norm_num) (d.pos x)).ne',Real.log_exp]
  ring

theorem time_level (x : level Φ) : time Φ x.val = 0 := by
  rw [time,x.property,Real.log_one,zero_div]

def project (d : Data b Φ) (x : target v) : level Φ :=
  ⟨radial b (-time Φ x) x,by
    change 2 * Φ _ = 1
    rw [d.scales,mul_left_comm,time,show 2 * -(Real.log (2 * Φ x) / 2) =
      -Real.log (2*Φ x) by ring,Real.exp_neg,Real.exp_log (mul_pos (by norm_num) (d.pos x)),
      inv_mul_cancel₀ (mul_pos (by norm_num) (d.pos x)).ne']⟩

theorem project_cont (d : Data b Φ) : Continuous (project d) :=
  ((radial_cont v b).comp ((time_cont d).neg.prodMk continuous_id)).subtype_mk _

theorem project_radial (d : Data b Φ) (s : ℝ) (x : target v) :
    project d (radial b s x) = project d x := by
  apply Subtype.ext
  change radial b _ (radial b s x) = radial b _ x
  rw [radial_add,time_radial d,show -(s + time Φ x) + s = - time Φ x by ring]

theorem project_level (d : Data b Φ) (x : level Φ) : project d x.val = x := by
  apply Subtype.ext
  change radial b _ x.val = x.val
  rw [time_level,neg_zero,radial_zero]

theorem to_cont (b : Plane) (Φ : target v → ℝ) :
    Continuous (fun t : ℝ × level Φ => radial b t.1 t.2.val) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro a
  simp only [Function.comp_def,radial_character]
  have hc : Continuous (fun t : ℝ × level Φ => t.2.val.val a) :=
    (continuous_apply a).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_fst.mul continuous_const))).mul hc

def product (d : Data b Φ) : (ℝ × level Φ) ≃ₜ target v where
  toFun t := radial b t.1 t.2.val
  invFun x := (time Φ x,project d x)
  left_inv := by
    rintro ⟨s,x⟩
    have ht : time Φ (radial b s x.val) = s := by rw [time_radial d,time_level,add_zero]
    have hp : project d (radial b s x.val) = x := by rw [project_radial,project_level]
    exact Prod.ext ht hp
  right_inv := by
    intro x
    change radial b _ (radial b _ x) = x
    rw [radial_add,add_neg_cancel,radial_zero]
  continuous_toFun := to_cont b Φ
  continuous_invFun := (time_cont d).prodMk (project_cont d)

def slice (v : ι → Vec) (G : Finset (lattice v)) : Set (lattice v → ℂ) :=
  {x | ∀ a, ‖x a‖ ≤ 1} ∩ characters (lattice v) ∩
    (⋃ a ∈ G.erase 0, {x | ‖x a‖ = 1})

theorem slice_compact (G : Finset (lattice v)) : IsCompact (slice v G) := by
  have hc : IsCompact {x : lattice v → ℂ | ∀ a, ‖x a‖ ≤ 1} := by
    apply isCompact_pi_infinite (s := fun _ => {x : ℂ | ‖x‖ ≤ 1})
    intro i
    simpa [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : ℂ) 1
  have hh : IsClosed (characters (lattice v)) := by
    unfold characters
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (continuous_apply _) continuous_const).inter ?_
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  exact (hc.inter_right hh).inter_right
    (isClosed_biUnion_finset fun a _ => isClosed_eq (continuous_apply a).norm continuous_const)

theorem slice_mem (G : Finset (lattice v)) : slice v G ⊆ target v := by
  rintro x ⟨⟨_,h⟩,hx⟩
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hx
  let g : Multiplicative (lattice v) →* ℂ := {
    toFun := fun y => x y.toAdd
    map_one' := h.1
    map_mul' := fun y z => h.2 y.toAdd z.toAdd }
  refine ⟨⟨AddMonoidAlgebra.lift ℂ ℂ (lattice v) g,fun m => ?_⟩,a,
    (Finset.mem_erase.mp ha).1,norm_ne_zero_iff.mp (show ‖x a‖ ≠ 0 from hx.trans_ne one_ne_zero)⟩
  rw [AddMonoidAlgebra.lift_single,one_smul]
  rfl

theorem freq_pos (hp : ReebSlice.positive v (direction b)) (a : lattice v) (ha : a ≠ 0) :
    0 < frequency (direction b) a.val := by
  let u : ℝ × Plane := (a.val.2.2,![a.val.1,a.val.2.1])
  have hu : u ∈ GoodCone.dual v := by
    intro i
    have h : GoodCone.form (v i) u = (ev (v i) a.val : ℝ) := by
      simp [GoodCone.form,u,ev]
      ring
    rw [h]
    exact_mod_cast a.property i
  have hn : u ≠ 0 := by
    intro e
    have h₁ : (a.val.2.2:ℝ) = 0 := congrArg Prod.fst e
    have h₂ : (a.val.1:ℝ) = 0 := congrArg (fun y : ℝ × Plane => y.2 0) e
    have h₃ : (a.val.2.1:ℝ) = 0 := congrArg (fun y : ℝ × Plane => y.2 1) e
    apply ha
    apply Subtype.ext
    change a.val = (0,0,0)
    exact Prod.ext (by exact_mod_cast h₂) (Prod.ext (by exact_mod_cast h₃) (by exact_mod_cast h₁))
  have h := hp u hu hn
  simp only [frequency,ReebSlice.pairing,u,Matrix.cons_val_zero,Matrix.cons_val_one] at h ⊢
  linarith

theorem witness (G : Finset (lattice v))
    (hg : AddSubmonoid.closure (G : Set (lattice v)) = ⊤)
    (x : target v) : ∃ i ∈ G.erase 0, x.val i ≠ 0 := by
  obtain ⟨a,ha,hn⟩ := x.property.2
  by_contra h
  have hh : ∀ m ∈ AddSubmonoid.closure (G : Set (lattice v)), x.val m ≠ 0 → m = 0 := by
    intro m hm
    induction hm using AddSubmonoid.closure_induction with
    | mem a hmem =>
      intro hx
      by_contra hne
      exact h ⟨a,Finset.mem_erase.mpr ⟨hne,hmem⟩,hx⟩
    | zero => exact fun _ => rfl
    | add a b _ _ ia ib =>
      rw [(target_characters v x.property).2]
      intro hne
      rw [ia (left_ne_zero_of_mul hne),ib (right_ne_zero_of_mul hne),add_zero]
  exact ha (hh a (by rw [hg]; exact AddSubmonoid.mem_top _) hn)

theorem bounded (G : Finset (lattice v))
    (hg : AddSubmonoid.closure (G : Set (lattice v)) = ⊤)
    (x : target v) (h : ∀ a ∈ G.erase 0, ‖x.val a‖ ≤ 1) (a : lattice v) :
    ‖x.val a‖ ≤ 1 := by
  have hm : a ∈ AddSubmonoid.closure (G : Set (lattice v)) := by
    rw [hg]; exact AddSubmonoid.mem_top _
  have hc := target_characters v x.property
  induction hm using AddSubmonoid.closure_induction with
  | mem b hb =>
    by_cases hz : b = 0
    · rw [hz,hc.1,norm_one]
    exact h _ (Finset.mem_erase.mpr ⟨hz,hb⟩)
  | zero => rw [hc.1,norm_one]
  | add a b _ _ ia ib =>
    rw [hc.2,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ib).trans ia

def bound (b : Plane) (x : target v) (a : lattice v) : ℝ :=
  -Real.log ‖x.val a‖ / frequency (direction b) a.val

theorem radial_norm (s : ℝ) (x : target v) (a : lattice v) :
    ‖(radial b s x).val a‖ = Real.exp (s * frequency (direction b) a.val) * ‖x.val a‖ := by
  rw [radial_character,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem radial_bound (hp : ReebSlice.positive v (direction b))
    (x : target v) {a : lattice v} (ha : a ≠ 0) (hn : x.val a ≠ 0) :
    ‖(radial b (bound b x a) x).val a‖ = 1 := by
  rw [radial_norm,bound,div_mul_cancel₀ _ (freq_pos hp a ha).ne',Real.exp_neg,
    Real.exp_log (norm_pos_iff.mpr hn),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem hit (hp : ReebSlice.positive v (direction b)) (G : Finset (lattice v))
    (hg : AddSubmonoid.closure (G : Set (lattice v)) = ⊤)
    (x : target v) : ∃ s : ℝ, (radial b s x).val ∈ slice v G := by
  let T := (G.erase 0).filter fun a => x.val a ≠ 0
  obtain ⟨a,ha,hn⟩ := witness G hg x
  have ht : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hn⟩⟩
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image T (bound b x) ht
  obtain ⟨hm',hn'⟩ := Finset.mem_filter.mp hm
  refine ⟨bound b x m,⟨bounded G hg _ ?_,target_characters v (radial _ _ _).property⟩,
    mem_iUnion₂.mpr ⟨m,hm',radial_bound hp x (Finset.mem_erase.mp hm').1 hn'⟩⟩
  intro k hk
  by_cases hz : x.val k = 0
  · simp [radial_norm,hz]
  have hk' := (Finset.mem_erase.mp hk).1
  rw [← radial_bound hp x hk' hz,radial_norm,radial_norm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (hmin k (Finset.mem_filter.mpr ⟨hk,hz⟩)) (freq_pos hp k hk').le)) (norm_nonneg _)

theorem compact_level (d : Data b Φ) (hp : ReebSlice.positive v (direction b))
    (fg : AddMonoid.FG (lattice v)) : IsCompact (level Φ) := by
  obtain ⟨G,hg⟩ := AddMonoid.isAddFG_iff.mp fg
  let _ : CompactSpace (slice v G) := isCompact_iff_compactSpace.mp (slice_compact G)
  let i : slice v G → target v := fun x => ⟨x.val,slice_mem G x.property⟩
  have hc : Continuous i := continuous_subtype_val.subtype_mk _
  have hs : Function.Surjective (project d ∘ i) := by
    intro y
    obtain ⟨s,h⟩ := hit hp G hg y.val
    refine ⟨⟨_,h⟩,?_⟩
    change project d (radial b s y.val) = y
    rw [project_radial,project_level]
  exact isCompact_iff_compactSpace.mpr (hs.compactSpace ((project_cont d).comp hc))

open Transverse Levi ConeHessian

variable [Fintype ι] [Nonempty ι] {S : Solution (interior (body v b))}

/-- The same potential witnessing the chart theorem. -/
def potential (h : ChartConclusion v b S) : target v → ℝ := h.choose

omit [Nonempty ι] in
theorem potential_data (cov : Covering v) (h : ChartConclusion v b S) :
    Data b (potential h) := by
  refine ⟨h.choose_spec.1,potential_cont cov _ ?_,h.choose_spec.2.2.1⟩
  exact fun P z hz => (h.choose_spec.2.2.2.2.2 P z hz).1

theorem section_conclusion (F : Fan ι)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2) (hb : b ∈ interior F.body)
    (fg : AddMonoid.FG (lattice v)) (cov : Covering v) (h : ChartConclusion v b S) :
    let Φ := potential h
    Continuous Φ ∧ IsCompact (level Φ) ∧
      ∃ e : (ℝ × level Φ) ≃ₜ target v, (∀ s l, e (s,l) = radial b s l.val) ∧
        ∀ y, (e.symm y).1 = Real.log (2 * Φ y) / 2 := by
  let d := potential_data cov h
  exact ⟨d.cont,compact_level d ((ReebSlice.positive_iff F v hv b).mpr hb) fg,
    product d,fun _ _ => rfl,fun _ => rfl⟩

theorem pentagon_section (hb : b ∈ interior PentagonGeometry.fan.body)
    (d : Label.Data PentagonToric.ray PentagonGeometry.fan b) :
    let Φ := potential (pentagon_chart hb d).1
    Continuous Φ ∧ IsCompact (level Φ) ∧
      ∃ e : (ℝ × level Φ) ≃ₜ target PentagonToric.ray, (∀ s l, e (s,l) = radial b s l.val) ∧
        ∀ y, (e.symm y).1 = Real.log (2 * Φ y) / 2 :=
  section_conclusion _ GoodCone.Pentagon.dual_eq hb pentagon_fg.1 Pentagon.covered
    (pentagon_chart hb d).1

theorem hexagon_section (hb : b ∈ interior HexagonFan.fan.body)
    (d : Label.Data HexagonToric.ray HexagonFan.fan b) :
    let Φ := potential (hexagon_chart hb d).1
    Continuous Φ ∧ IsCompact (level Φ) ∧
      ∃ e : (ℝ × level Φ) ≃ₜ target HexagonToric.ray, (∀ s l, e (s,l) = radial b s l.val) ∧
        ∀ y, (e.symm y).1 = Real.log (2 * Φ y) / 2 :=
  section_conclusion _ GoodCone.Hexagon.dual_eq hb hexagon_fg.1 Hexagon.covered
    (hexagon_chart hb d).1

end PolarVolumes.Analytic.Section

#print axioms PolarVolumes.Analytic.Section.pentagon_section
#print axioms PolarVolumes.Analytic.Section.hexagon_section
