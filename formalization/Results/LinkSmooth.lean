import Results.LinkChart
import Results.Stereo
import Mathlib.Geometry.Manifold.IsManifold.Basic

noncomputable section
open scoped ContDiff Manifold Topology
namespace PolarVolumes.Reduction
open Set
open PentagonToric (Vec)
namespace Patch
variable {ι : Type} [Fintype ι] {v : ι → Vec} (p : Patch v)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
def PD (x : E) (f : E → U) := ContDiffAt ℝ ∞ (fun t => exp (f t)) x
variable {f g : E → U}

theorem PD.const (a : U) : PD x (fun _ => a) := contDiffAt_const

theorem PD.add (h : PD x f) (k : PD x g) : PD x (fun t => f t + g t) := by
  unfold PD at *
  simp only [exp_add]
  exact h.mul k

theorem PD.neg (h : PD x f) : PD x (fun t => -f t) := by
  unfold PD exp at *
  simp only [AddCircle.toCircle_neg,Circle.coe_inv]
  exact h.inv (Circle.coe_ne_zero _)

theorem PD.sub (h : PD x f) (k : PD x g) : PD x (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem PD.nsmul (h : PD x f) (m : ℕ) : PD x (fun t => m • f t) := by
  unfold PD exp at *
  simp only [AddCircle.toCircle_nsmul,Circle.coe_pow]
  exact h.pow _

theorem PD.smul (h : PD x f) (m : ℤ) : PD x (fun t => m • f t) := by
  cases m with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => simpa using (h.nsmul (n+1)).neg

theorem PD.sum {α : Type} (s : Finset α) (a : E → α → U)
    (ha : ∀ i, PD x (fun t => a t i)) : PD x (fun t => ∑ i ∈ s, a t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PD.const (x := x) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (ha i).add ih

theorem PD.lin {a : E → T} (ha : ∀ i, PD x (fun t => a t i)) (u w : Vec) :
    PD x (fun t => lin u w (a t)) :=
  (((ha 0).smul _).sub ((ha 1).smul _)).add ((ha 2).smul _)

theorem PD.angle {a : E → ℂ} (h : ContDiffAt ℝ ∞ a x) (hn : a x ≠ 0) :
    PD x (fun t => angle (a t)) := by
  have h₁ : ContDiffAt ℝ ∞ (fun t => (‖a t‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (h.norm ℝ hn)
  unfold PD
  apply (h.mul (h₁.inv (by simpa using hn))).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne hn] with t ht
  rw [Pi.inv_apply, ← div_eq_mul_inv]
  exact (eq_div_iff (by simpa using ht : (‖a t‖ : ℂ) ≠ 0)).mpr
    (by rw [mul_comm,phase_eq])

open scoped Classical

def SmoothS (s : Splitting v) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (a : E → T),
    (∀ i, PD x (fun t => a t i)) → ∀ k, PD x (fun t => s.lift (a t) k)

theorem p_smooth : SmoothS pentagon := by
  intro E inst inst' x a h k
  fin_cases k
  · exact ((h 2).sub (h 0)).add ((h 1).nsmul 2)
  · exact (h 0).sub ((h 1).nsmul 3)
  · exact h 1
  · exact PD.const 0
  · exact PD.const 0

theorem h_smooth : SmoothS hexagon := by
  intro E inst inst' x a h k
  fin_cases k
  · exact h 0
  · exact ((h 1).sub ((h 0).nsmul 2)).sub (h 2)
  · exact (((h 2).nsmul 2).add (h 0)).sub (h 1)
  · exact PD.const 0
  · exact PD.const 0
  · exact PD.const 0

theorem smooth_project (a : E → ι → ℂ) (hs : ∀ i, ContDiffAt ℝ ∞ (fun t => a t i) x)
    (hn : ∀ k, k ≠ p.i → k ≠ p.j → a x k ≠ 0) :
    ContDiffAt ℝ ∞ (fun t => (p.project (a t)).1) x ∧
    ContDiffAt ℝ ∞ (fun t => (p.project (a t)).2.1) x ∧
    PD x (fun t => (p.project (a t)).2.2) := by
  have h₁ (k : ι) : PD x (fun t => p.rel (a t) k) := by
    by_cases hk : k = p.i ∨ k = p.j
    · simp only [rel,hk,ite_true]; exact PD.const _
    obtain ⟨hi,hj⟩ := not_or.mp hk
    simp only [rel,hk,ite_false]
    exact PD.angle (hs k) (hn k hi hj)
  have h₂ (i : Fin 3) : PD x (fun t => β v (p.rel (a t)) i) :=
    PD.sum Finset.univ (fun t k => rays v k i • p.rel (a t) k) fun k => (h₁ k).smul _
  have h₃ : PD x (fun t => p.L (β v (p.rel (a t)))) :=
    PD.lin (a := fun t => β v (p.rel (a t))) h₂ _ _
  have h₄ : PD x (fun t => p.M (β v (p.rel (a t)))) :=
    PD.lin (a := fun t => β v (p.rel (a t))) h₂ _ _
  unfold PD at h₃ h₄
  exact ⟨h₃.mul (hs _),h₄.mul (hs _),PD.lin (a := fun t => β v (p.rel (a t))) h₂ _ _⟩

def pull (s : Splitting v) (y : Model) (k : ι) : ℂ :=
  exp (s.lift (axis p.w y.2.2) k) * p.stub y k

theorem smooth_pull (s : Splitting v) (hs : SmoothS s) (f : E → Model)
    (hf : f x ∈ p.target)
    (hu : ContDiffAt ℝ ∞ (fun t => (f t).1) x)
    (hv : ContDiffAt ℝ ∞ (fun t => (f t).2.1) x)
    (hw : PD x (fun t => (f t).2.2)) (k : ι) :
    ContDiffAt ℝ ∞ (fun t => p.pull s (f t) k) x := by
  have hβ : ∀ i, PD x (fun t => axis p.w (f t).2.2 i) := by
    intro i
    fin_cases i
    · exact hw.smul p.w.1
    · exact hw.smul p.w.2.1
    · exact hw.smul p.w.2.2
  have h := hs E x (fun t => axis p.w (f t).2.2) hβ k
  unfold PD at h
  apply h.mul
  change ContDiffAt ℝ ∞ (fun t => p.stub (f t) k) x
  by_cases h₁ : p.i = k
  · simpa only [stub,h₁,ite_true] using hu
  by_cases h₂ : p.j = k
  · simpa only [stub,h₁,h₂,ite_false,ite_true] using hv
  simp only [stub,h₁,h₂,ite_false]
  have hr : ContDiffAt ℝ ∞ (fun t => p.rad (f t) k) x := by
    have ha := hu.norm_sq ℝ
    have hb := hv.norm_sq ℝ
    simp only [rad,lift,twoplane,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    fun_prop
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (hr.sqrt (hf k (Ne.symm h₁) (Ne.symm h₂)).ne')

theorem pull_read (s : Splitting v) (q : Patch v) (d : Link v) (y : Model)
    (hy : y ∈ p.target) (hq : p.write s d y ∈ q.source) :
    q.read (p.write s d y) = q.project (p.pull s y) ∧
    ∀ k, k ≠ q.i → k ≠ q.j → p.pull s y k ≠ 0 := by
  rw [write,dite_eq_left hy] at hq ⊢
  have h := (q.source_mk _).mp hq
  exact ⟨q.read_mk _ h,h⟩

abbrev Coord := ℂ × ℂ × ℝ

theorem dim_coord : Module.finrank ℝ Coord = 5 := by
  simp [Coord,Module.finrank_prod,Complex.finrank_real_complex]

def phaseChart (a : U) : OpenPartialHomeomorph Model Coord :=
  (OpenPartialHomeomorph.refl ℂ).prod
    ((OpenPartialHomeomorph.refl ℂ).prod (Stereo.chart a))

def localChart (s : Splitting v) (d : Link v) (a : U) :=
  (p.chart s d).trans (phaseChart a)

def fromCoord (a : U) (y : Coord) : Model :=
  (y.1,y.2.1,(Stereo.chart a).symm y.2.2)

def overlap (s : Splitting v) (q : Patch v) (d d' : Link v) (a b : U) :=
  ((p.localChart s d a).symm.trans (q.localChart s d' b)).source

theorem in_overlap (s : Splitting v) (q : Patch v) (d d' : Link v) (a b : U)
    (y : Coord) (hy : y ∈ p.overlap s q d d' a b) :
    fromCoord a y ∈ p.target ∧
    p.write s d (fromCoord a y) ∈ q.source ∧
    (q.read (p.write s d (fromCoord a y))).2.2 ∈ (Stereo.chart b).source :=
  ⟨hy.1.2,hy.2.1,hy.2.2.2.2⟩

theorem smooth_transition (s : Splitting v) (hs : SmoothS s) (q : Patch v)
    (d d' : Link v) (a b : U) (y : Coord) (hy : y ∈ p.overlap s q d d' a b) :
    ContDiffAt ℝ ∞ ((p.localChart s d a).symm.trans (q.localChart s d' b)) y := by
  obtain ⟨ht,hq,hb⟩ := p.in_overlap s q d d' a b y hy
  let f := fromCoord a
  let z := fun t => p.pull s (f t)
  have hw : PD y (fun t => (f t).2.2) :=
    (Stereo.encode a).contDiffAt.comp y
      (show ContDiffAt ℝ ∞ (fun t : Coord => t.2.2) y by fun_prop)
  have hz (k : ι) : ContDiffAt ℝ ∞ (fun t => z t k) y :=
    p.smooth_pull s hs f ht contDiffAt_fst
      (show ContDiffAt ℝ ∞ (fun t : Coord => t.2.1) y by fun_prop) hw k
  obtain ⟨he,hn⟩ := p.pull_read s q d (f y) ht hq
  obtain ⟨h₁,h₂,h₃⟩ := q.smooth_project z hz hn
  let g := fun t => (q.project (z t)).2.2
  have h₄ := Stereo.decode b g y (by rw [he] at hb; exact hb) h₃
  apply (h₁.prodMk (h₂.prodMk h₄)).congr_of_eventuallyEq
  have ho : IsOpen (p.overlap s q d d' a b) :=
    ((p.localChart s d a).symm.trans (q.localChart s d' b)).open_source
  filter_upwards [ho.eventually_mem hy] with t ht'
  obtain ⟨h₅,h₆,_⟩ := p.in_overlap s q d d' a b t ht'
  have eq := (p.pull_read s q d (f t) h₅ h₆).1
  exact congrArg (phaseChart b) eq

def Covering (s : Splitting v) := ∀ d : Link v, ∃ q : Patch v, d ∈ (q.chart s d).source

@[instance_reducible] def coordSpace (s : Splitting v) (h : Covering s) : ChartedSpace Coord (Link v) where
  atlas := {e | ∃ q : Patch v, ∃ d a, e = q.localChart s d a}
  chartAt d := (h d).choose.localChart s d ((h d).choose.read d).2.2
  mem_chart_source d := ⟨(h d).choose_spec,mem_univ _,mem_univ _,Stereo.centered _⟩
  chart_mem_atlas d := ⟨_,d,_,rfl⟩

theorem coordManifold (s : Splitting v) (h : Covering s) (hs : SmoothS s) :
    letI := coordSpace s h
    IsManifold 𝓘(ℝ,Coord) ∞ (Link v) := by
  let _ := coordSpace s h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,d,a,rfl⟩ ⟨q,d',b,rfl⟩ y hy
  exact (p.smooth_transition s hs q d d' a b y hy.1).contDiffWithinAt

instance pentagonChart : ChartedSpace Coord (Link PentagonToric.ray) :=
  coordSpace pentagon Pentagon.covered
instance hexagonChart : ChartedSpace Coord (Link HexagonToric.ray) :=
  coordSpace hexagon Hexagon.covered

theorem pentagon_link : IsManifold 𝓘(ℝ,Coord) ∞ (Link PentagonToric.ray) :=
  coordManifold pentagon Pentagon.covered p_smooth

theorem hexagon_link : IsManifold 𝓘(ℝ,Coord) ∞ (Link HexagonToric.ray) :=
  coordManifold hexagon Hexagon.covered h_smooth

end Patch
end PolarVolumes.Reduction
