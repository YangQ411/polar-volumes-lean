import Results.RadialSection
import Results.LinkSmooth

noncomputable section
namespace PolarVolumes.Analytic.Section
set_option maxHeartbeats 260000
open Set Moment Toric Area Comparison Transfer
open PentagonToric (Vec)
open Patch (radial)
open Reduction.Patch (Model U angle exp exp_norm exp_inj phase_eq angle_cont exp_cont Coord phaseChart)
open scoped Classical ContDiff Topology Manifold

def unpack (q : Model) : W := ![q.1,q.2.1,exp q.2.2]
def pack (z : W) : Model := (z 0,z 1,angle (z 2))

theorem unpack_unit (q : Model) : ‖unpack q 2‖ = 1 := exp_norm _

theorem unpack_cyl (q : Model) : unpack q ∈ cylinder :=
  norm_ne_zero_iff.mp ((unpack_unit q).trans_ne one_ne_zero)

theorem unpack_pack (z : W) (h : ‖z 2‖ = 1) : unpack (pack z) = z := by
  have h₂ := phase_eq (z 2)
  rw [h,Complex.ofReal_one,one_mul] at h₂
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h₂

theorem pack_unpack (q : Model) : pack (unpack q) = q := by
  have h : angle (exp q.2.2) = q.2.2 := by
    apply exp_inj
    simpa using phase_eq (exp q.2.2)
  exact Prod.ext rfl (Prod.ext rfl h)

theorem unpack_cont : Continuous unpack := by
  apply continuous_pi
  intro k
  fin_cases k
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact exp_cont.comp (continuous_snd.comp continuous_snd)

theorem pack_cont {z : W} (hz : z ∈ cylinder) : ContinuousAt pack z :=
  (continuous_apply 0).continuousAt.prodMk
    ((continuous_apply 1).continuousAt.prodMk
      ((angle_cont _ hz).comp (f:=fun y : W => y 2) (continuous_apply 2).continuousAt))

variable {ι : Type} [Fintype ι] {v : ι → Vec} {b : Plane}
    {Φ : target v → ℝ} (P : Patch v)

def adjust (b : Plane) (x : target v) : target v := radial b (bound b x P.w) x

omit [Fintype ι] in
theorem adjust_source (b : Plane) (x : target v) :
    adjust P b x ∈ P.source ↔ x ∈ P.source :=
  P.preserves (uniformize_torus _) x

omit [Fintype ι] in
theorem adjust_radial (hp : ReebSlice.positive v (direction b))
    (x : target v) (hx : x ∈ P.source) (s : ℝ) :
    adjust P b (radial b s x) = adjust P b x := by
  have hh : frequency (direction b) P.w.val ≠ 0 := (freq_pos hp _ P.w_ne).ne'
  rw [adjust,adjust,radial_add]
  congr 1
  rw [bound,bound,radial_norm,Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hx),Real.log_exp]
  field_simp
  ring

theorem adjust_unit (hp : ReebSlice.positive v (direction b))
    (x : target v) (hx : x ∈ P.source) :
    ‖P.read (adjust P b x) 2‖ = 1 :=
  radial_bound hp x P.w_ne hx

theorem adjust_write (q : Model) :
    adjust P b (P.write (unpack q)) = P.write (unpack q) := by
  have h : bound b (P.write (unpack q)) P.w = 0 := by
    rw [bound,P.write_val _ (unpack_cyl q),P.monomial_w,unpack_unit,Real.log_one,neg_zero,zero_div]
  rw [adjust,h,radial_zero]

omit [Fintype ι] in
theorem adjust_cont (b : Plane) (x : target v) (hx : x ∈ P.source) :
    ContinuousAt (adjust P b) x := by
  have hn : ContinuousAt (fun y : target v => ‖y.val P.w‖) x :=
    ((continuous_apply _).comp continuous_subtype_val).continuousAt.norm
  have hb : ContinuousAt (fun y => bound b y P.w) x :=
    (hn.log (norm_ne_zero_iff.mpr hx)).neg.div_const _
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply continuousAt_pi.mpr
  intro a
  simp only [Function.comp_def,adjust,radial_character]
  exact (Complex.continuous_ofReal.continuousAt.comp
    ((hb.mul continuousAt_const).rexp)).mul ((continuous_apply a).comp continuous_subtype_val).continuousAt

def readLevel (b : Plane) (x : level Φ) : Model := pack (P.read (adjust P b x.val))
def writeLevel (d : Data b Φ) (q : Model) : level Φ := project d (P.write (unpack q))

theorem readLevel_cont (b : Plane) (x : level Φ) (hx : x.val ∈ P.source) :
    ContinuousAt (readLevel P b) x := by
  have ha := (adjust_source P b x.val).mpr hx
  have ht : ContinuousAt P.read (adjust P b x.val) := P.chart.continuousAt ha
  have h := ((pack_cont (z:=P.read _) ha).comp ht).comp (adjust_cont P b x.val hx)
  exact h.comp (f:=fun y : level Φ => y.val) continuous_subtype_val.continuousAt

theorem writeLevel_cont (d : Data b Φ) : Continuous (writeLevel P d) :=
  (project_cont d).comp (P.write_cont.comp_continuous unpack_cont unpack_cyl)

theorem writeLevel_source (d : Data b Φ) (q : Model) : (writeLevel P d q).val ∈ P.source :=
  (P.preserves (uniformize_torus _) _).mpr (P.chart.map_target (unpack_cyl q))

theorem read_write_level (d : Data b Φ) (hp : ReebSlice.positive v (direction b)) (q : Model) :
    readLevel P b (writeLevel P d q) = q := by
  have hs : P.write (unpack q) ∈ P.source := P.chart.map_target (unpack_cyl q)
  change pack (P.read (adjust P b (radial b _ (P.write (unpack q))))) = q
  rw [adjust_radial P hp _ hs,adjust_write,P.read_write _ (unpack_cyl q),pack_unpack]

theorem write_read_level (d : Data b Φ) (hp : ReebSlice.positive v (direction b))
    (x : level Φ) (hx : x.val ∈ P.source) :
    writeLevel P d (readLevel P b x) = x := by
  rw [writeLevel,readLevel,unpack_pack _ (adjust_unit P hp _ hx),
    P.write_read _ ((adjust_source P _ _).mpr hx),adjust,project_radial,project_level]

def levelChart (d : Data b Φ) (hp : ReebSlice.positive v (direction b)) :
    OpenPartialHomeomorph (level Φ) Model where
  toFun := readLevel P b
  invFun := writeLevel P d
  source := Subtype.val ⁻¹' P.source
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := writeLevel_source P d q
  left_inv' := write_read_level P d hp
  right_inv' q _ := read_write_level P d hp q
  open_source := P.open_source.preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun x hx := (readLevel_cont P b x hx).continuousWithinAt
  continuousOn_invFun := (writeLevel_cont P d).continuousOn

def localChart (d : Data b Φ) (hp : ReebSlice.positive v (direction b)) (a : U) :=
  (levelChart P d hp).trans (phaseChart a)

def coordinate (a : U) (y : Coord) : W :=
  unpack (Reduction.Patch.fromCoord a y)

theorem coord_cyl (a : U) (y : Coord) : coordinate a y ∈ cylinder := unpack_cyl _

theorem coordinate_smooth (a : U) : ContDiff ℝ ∞ (coordinate a) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  · change ContDiff ℝ ∞ (fun x : Coord => x.2.1)
    exact contDiff_fst.comp contDiff_snd
  · exact (Stereo.encode a).comp (contDiff_snd.comp contDiff_snd)

def scale (b : Plane) (s : ℝ) (z : W) : W :=
  P.diagonal (uniformize (Patch.radialLog b s)) z

theorem scale_read (b : Plane) (s : ℝ) (x : target v) (hx : x ∈ P.source) :
    P.read (radial b s x) = scale P b s (P.read x) := P.read_act (uniformize_torus _) x hx

omit [Fintype ι] in
theorem scale_smooth (b : Plane) : ContDiff ℝ ∞ (fun y : ℝ × W => scale P b y.1 y.2) := by
  apply contDiff_pi.mpr
  intro i
  have h (s : ℝ) (m : Vec) : χ (uniformize (Patch.radialLog b s)) m =
      (Real.exp (s * frequency (direction b) m) : ℂ) := by
    simp only [χ,Patch.radial_formula,Complex.ofReal_exp,← Complex.exp_int_mul,← Complex.exp_add]
    congr 1
    unfold frequency
    push_cast
    ring
  simp only [scale,Patch.diagonal,h]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const).exp).mul
    ((ContinuousLinearMap.proj i : W →L[ℝ] ℂ).contDiff.comp contDiff_snd)

def normalize (b : Plane) (z : W) : W :=
  scale P b (-Real.log ‖z 2‖ / frequency (direction b) P.w.val) z

omit [Fintype ι] in
theorem normalize_cyl (b : Plane) {z : W} (hz : z ∈ cylinder) :
    normalize P b z ∈ cylinder := P.diagonal_cylinder (uniformize_torus _) hz

theorem normalize_read (b : Plane) (x : target v) (hx : x ∈ P.source) :
    P.read (adjust P b x) = normalize P b (P.read x) := scale_read P b _ _ hx

theorem smooth_component {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℂ) (e : E) (h : ContDiffAt ℝ ∞ g e) (hn : g e ≠ 0) (r : ℝ) :
    ContDiffAt ℝ ∞ (fun x => -Real.log ‖g x‖ / r) e :=
  ((h.norm ℝ hn).log (norm_ne_zero_iff.mpr hn)).neg.div_const r

theorem smooth_rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℂ) (e : E) (h : ContDiffAt ℝ ∞ g e) (hn : g e ≠ 0) (r : ℝ)
    (F : ℝ × E → E) (hf : ContDiff ℝ ∞ F) :
    ContDiffAt ℝ ∞ (fun x => F (-Real.log ‖g x‖ / r,x)) e :=
  hf.contDiffAt.comp e ((smooth_component g e h hn r).prodMk contDiffAt_id)

omit [Fintype ι] in
theorem normalize_smooth (b : Plane) {z : W} (hz : z ∈ cylinder) :
    ContDiffAt ℝ ∞ (normalize P b) z := by
  exact smooth_rescale (fun x : W => x 2) z
    (ContinuousLinearMap.proj 2 : W →L[ℝ] ℂ).contDiff.contDiffAt hz
    (frequency (direction b) P.w.val) (fun y => scale P b y.1 y.2) (scale_smooth P b)

variable (Q : Patch v) (d : Data b Φ) (hp : ReebSlice.positive v (direction b))

def inter (a c : U) := ((localChart P d hp a).symm.trans (localChart Q d hp c)).source

def transform (b : Plane) (a : U) (y : Coord) : W :=
  normalize Q b (P.transition Q (coordinate a y))

theorem inter_source {a c : U} {y : Coord} (h : y ∈ inter P Q d hp a c) :
    coordinate a y ∈ P.overlap Q := by
  have hx : (writeLevel P d (Reduction.Patch.fromCoord a y)).val ∈ Q.source := h.2.1
  exact ⟨coord_cyl a y,(Q.preserves (uniformize_torus _) _).mp hx⟩

theorem inter_eq {a c : U} {y : Coord} (h : y ∈ inter P Q d hp a c) :
    readLevel Q b ((localChart P d hp a).symm y) = pack (transform P Q b a y) := by
  have hx : P.write (coordinate a y) ∈ Q.source := (inter_source P Q d hp h).2
  change pack (Q.read (adjust Q b (radial b _ (P.write (coordinate a y))))) = _
  rw [adjust_radial Q hp _ hx,normalize_read Q _ _ hx]
  rfl

theorem transition_smooth (a c : U) (y : Coord) (h : y ∈ inter P Q d hp a c) :
    ContDiffAt ℝ ∞ ((localChart P d hp a).symm.trans (localChart Q d hp c)) y := by
  have hx := inter_source P Q d hp h
  let g := transform P Q b a
  have ht : ContDiffAt ℝ ∞ (P.transition Q) (coordinate a y) :=
    (P.analytic_transition Q _ hx).contDiffAt.restrict_scalars ℝ
  have hs : ContDiffAt ℝ ∞ g y :=
    (normalize_smooth Q b (P.in_target Q hx)).comp y
      (ht.comp y (coordinate_smooth a).contDiffAt)
  have hn : g y 2 ≠ 0 := normalize_cyl Q b (P.in_target Q hx)
  have h₂ := Reduction.Patch.PD.angle (contDiffAt_pi.mp hs 2) hn
  have hc : (readLevel Q b ((localChart P d hp a).symm y)).2.2 ∈ (Stereo.chart c).source :=
    h.2.2.2.2
  rw [inter_eq P Q d hp h] at hc
  have hd := Stereo.decode c (fun t => angle (g t 2)) y hc h₂
  apply ((contDiffAt_pi.mp hs 0).prodMk ((contDiffAt_pi.mp hs 1).prodMk hd)).congr_of_eventuallyEq
  have ho : IsOpen (inter P Q d hp a c) :=
    ((localChart P d hp a).symm.trans (localChart Q d hp c)).open_source
  filter_upwards [ho.eventually_mem h] with t ht'
  exact congrArg (phaseChart c) (inter_eq P Q d hp ht')

variable (cov : Patch.Covering v)

@[instance_reducible] def levelSpace (d : Data b Φ) (hp : ReebSlice.positive v (direction b))
    (cov : Patch.Covering v) : ChartedSpace Coord (level Φ) where
  atlas := {e | ∃ (P : Patch v) (a : U), e = localChart P d hp a}
  chartAt x := localChart (cov x.val).choose d hp (readLevel (cov x.val).choose b x).2.2
  mem_chart_source x := ⟨(cov x.val).choose_spec,mem_univ _,mem_univ _,Stereo.centered _⟩
  chart_mem_atlas _ := ⟨_,_,rfl⟩

theorem manifold :
    letI := levelSpace d hp cov
    IsManifold 𝓘(ℝ,Coord) ∞ (level Φ) := by
  let _ := levelSpace d hp cov
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨P,a,rfl⟩ ⟨Q,c,rfl⟩ y hy
  exact (transition_smooth P Q d hp a c y hy.1).contDiffWithinAt

end PolarVolumes.Analytic.Section
