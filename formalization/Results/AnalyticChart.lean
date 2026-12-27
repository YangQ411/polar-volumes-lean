import Results.MomentImage
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Geometry.Manifold.IsManifold.Basic

noncomputable section
namespace PolarVolumes.Analytic
open Toric Moment Set
open PentagonToric (Vec)
open scoped Classical Manifold ContDiff
abbrev W := Fin 3 → ℂ
variable {ι : Type} {v : ι → Vec}

structure Patch (v : ι → Vec) where
  i : ι
  j : ι
  c : Vec
  hd : PentagonToric.det (v i) (v j) c = 1
  hp : ∀ k, k ≠ i → k ≠ j → 0 < PentagonToric.det (v i) (v j) (v k)
  hc : c.2.2 = 0
  hv : ∀ k, (v k).2.2 = 1

def cylinder : Set W := {z | z 2 ≠ 0}

def coeff (z : W) (b : Std) : ℂ := (z 0 ^ b.1 * z 1 ^ b.2.1) * z 2 ^ b.2.2

theorem coeff_add (z : W) (hz : z 2 ≠ 0) (a b : Std) :
    coeff z (a+b) = coeff z a * coeff z b := by
  simp only [coeff,Prod.fst_add,Prod.snd_add,pow_add,zpow_add₀ hz]
  ring

theorem coeff_all (H : AddMonoidAlgebra ℂ Std →ₐ[ℂ] ℂ) :
    ∃ z : W, z 2 ≠ 0 ∧ ∀ b, coeff z b = charValue H b := by
  have hk (b : ℤ) : torusPart H b = torusPart H 1 ^ b := by
    have pos (a : ℕ) : torusPart H (a:ℤ) = torusPart H 1 ^ (a:ℤ) := by
      simpa using torusPart_mul H (a:ℤ) 1 (by omega)
    cases b with
    | ofNat n => exact pos n
    | negSucc n =>
      have h := torusPart_add H (Int.negSucc n) ((n+1:ℕ):ℤ)
      rw [show Int.negSucc n + ((n+1:ℕ):ℤ) = 0 by omega,pos] at h
      apply mul_right_cancel₀ (zpow_ne_zero ((n+1:ℕ):ℤ) (torusPart_ne_zero H 1))
      rw [← h,← zpow_add₀ (torusPart_ne_zero H 1)]
      rw [show Int.negSucc n + ((n+1:ℕ):ℤ) = 0 by omega,zpow_zero]
      exact char_zero H
  refine ⟨![charValue H (1,0,0),charValue H (0,1,0),torusPart H 1],torusPart_ne_zero H 1,?_⟩
  intro b
  have eq : b = b.1 • ((1,0,0):Std) + b.2.1 • ((0,1,0):Std) + (0,0,b.2.2) := by
    ext <;> simp
  conv_rhs => rw [eq,char_add,char_add,char_nat,char_nat]
  exact congrArg ((charValue H (1,0,0)^b.1 * charValue H (0,1,0)^b.2.1) * ·) (hk _).symm

namespace Patch
variable (P : Patch v)

def w : lattice v := ⟨cross (v P.i) (v P.j), by
  intro k
  by_cases hi : k = P.i
  · rw [hi,ev_left]
  by_cases hj : k = P.j
  · rw [hj,ev_right]
  rw [ev_cross]
  exact (P.hp k hi hj).le⟩

def f := localizeAt v P.i P.j P.c

theorem fw : P.f P.w = (0,0,1) := by
  simp [f,localizeAt,w,ev_left,ev_right,ev_cross,P.hd]

theorem w_ne : P.w ≠ 0 := by
  intro h
  have e := P.fw
  rw [h,map_zero] at e
  exact (by decide : (0:Std) ≠ (0,0,1)) e

variable [Fintype ι]
theorem shift (b : Std) : ∃ n : ℕ, ∃ a : lattice v, P.f a = b + n • P.f P.w := by
  let m : Vec := (b.1,b.2.1,b.2.2)
  let a := expand (v P.i) (v P.j) P.c m
  have hb : (ev (v P.i) a,ev (v P.j) a,ev P.c a) = m := coordinates _ _ _ P.hd _
  simp only [m,Prod.mk.injEq] at hb
  have hz (k : ι) (h : ev (v k) P.w.val = 0) : 0 ≤ ev (v k) a := by
    by_cases ki : k = P.i
    · rw [ki,hb.1]; exact Nat.cast_nonneg _
    by_cases kj : k = P.j
    · rw [kj,hb.2.1]; exact Nat.cast_nonneg _
    rw [w,ev_cross] at h
    exact ((P.hp k ki kj).ne' h).elim
  obtain ⟨n,h⟩ := shift_nonnegative v a _ P.w.property hz
  refine ⟨n,⟨_,h⟩,?_⟩
  simp [f,localizeAt,w,ev_left,ev_right,hb.1,hb.2.1,hb.2.2,-nsmul_eq_mul]
  apply Prod.ext
  · simp
  · apply Prod.ext <;> simp

def powers (b : Std) : ℕ := (P.shift b).choose
def exponent (b : Std) : lattice v := (P.shift b).choose_spec.choose

theorem exponent_eq (b : Std) :
    P.f (P.exponent b) = b + P.powers b • P.f P.w := (P.shift b).choose_spec.choose_spec

def source : Set (target v) := {x | x.val P.w ≠ 0}
def monomial (z : W) (a : lattice v) := coeff z (P.f a)

omit [Fintype ι] in
theorem monomial_w (z : W) : P.monomial z P.w = z 2 := by simp [monomial,P.fw,coeff]

theorem monomial_mem (z : W) (hz : z ∈ cylinder) : P.monomial z ∈ target v := by
  let g : Multiplicative (lattice v) →* ℂ := {
    toFun := fun a => P.monomial z a.toAdd
    map_one' := by
      change coeff z (P.f 0) = 1
      simp [coeff]
    map_mul' := by
      intro a b
      change coeff z (P.f (a.toAdd+b.toAdd)) = _
      rw [map_add]
      exact coeff_add z hz _ _ }
  refine ⟨⟨AddMonoidAlgebra.lift ℂ ℂ (lattice v) g,fun a => ?_⟩,P.w,P.w_ne,?_⟩
  · rw [AddMonoidAlgebra.lift_single,one_smul]; rfl
  · rw [P.monomial_w]; exact hz

def write (z : W) : target v :=
  if h : z ∈ cylinder then ⟨P.monomial z,P.monomial_mem z h⟩
  else ⟨P.monomial 1,P.monomial_mem 1 one_ne_zero⟩

theorem write_val (z : W) (h : z ∈ cylinder) : (P.write z).val = P.monomial z := by
  rw [write,dite_eq_left h]

def ratio (b : Std) (x : lattice v → ℂ) := x (P.exponent b) / (x P.w)^P.powers b

def read (x : target v) : W := ![P.ratio (1,0,0) x.val,P.ratio (0,1,0) x.val,x.val P.w]

theorem ratio_mono (b : Std) (z : W) (h : z ∈ cylinder) :
    P.ratio b (P.monomial z) = coeff z b := by
  have hn : ∀ n : ℕ, coeff z (n • P.f P.w) = z 2 ^ n := by
    intro n
    simp [P.fw,coeff]
  rw [ratio,P.monomial_w,monomial,P.exponent_eq,coeff_add z h,hn,mul_div_cancel_right₀]
  exact pow_ne_zero _ h

theorem read_write (z : W) (h : z ∈ cylinder) : P.read (P.write z) = z := by
  funext i
  rw [read,P.write_val z h,P.ratio_mono _ z h,P.ratio_mono _ z h,P.monomial_w]
  fin_cases i <;> simp [coeff]

theorem write_read (x : target v) (hx : x ∈ P.source) : P.write (P.read x) = x := by
  obtain ⟨F,hF⟩ := x.property.1
  obtain ⟨H,hH⟩ := extend_point v P.i P.j P.c P.hd P.hp P.w rfl F
    ((hF P.w).trans_ne hx)
  obtain ⟨z,hz,h⟩ := coeff_all H
  have e : P.write z = x := by
    apply Subtype.ext
    rw [P.write_val z hz]
    exact funext fun a => (h (P.f a)).trans ((hH a).trans (hF a))
  rw [← e,P.read_write z hz]

omit [Fintype ι] in
theorem open_source : IsOpen P.source :=
  isOpen_ne_fun ((continuous_apply P.w).comp continuous_subtype_val) continuous_const

theorem open_cylinder : IsOpen cylinder :=
  isOpen_ne_fun (continuous_apply 2) continuous_const

theorem read_cont : ContinuousOn P.read P.source := by
  intro x hx
  have hc (a : lattice v) : ContinuousAt (fun y : target v => y.val a) x :=
    ((continuous_apply _).comp continuous_subtype_val).continuousAt
  have hr (b : Std) : ContinuousAt (fun y : target v => P.ratio b y.val) x :=
    (hc _).div ((hc _).pow _) (pow_ne_zero _ hx)
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hr _
  · exact hr _
  · exact hc _

theorem analytic_coeff (b : Std) {z : W} (hz : z ∈ cylinder) :
    AnalyticAt ℂ (fun y => coeff y b) z := by
  have h (i : Fin 3) : AnalyticAt ℂ (fun y : W => y i) z :=
    (show W →L[ℂ] ℂ from ContinuousLinearMap.proj i).analyticAt z
  exact (((h 0).pow _).mul ((h 1).pow _)).mul ((h 2).zpow hz)

theorem write_analytic (z : W) (hz : z ∈ cylinder) (a : lattice v) :
    AnalyticAt ℂ (fun y => (P.write y).val a) z := by
  apply (analytic_coeff (P.f a) hz).congr
  filter_upwards [open_cylinder.eventually_mem hz] with y hy
  rw [P.write_val y hy]
  rfl

theorem write_cont : ContinuousOn P.write cylinder := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact continuousAt_pi.mpr fun a => (P.write_analytic z hz a).continuousAt

def chart : OpenPartialHomeomorph (target v) W where
  toFun := P.read
  invFun := P.write
  source := P.source
  target := cylinder
  map_source' := fun _ h => h
  map_target' := by
    intro z hz
    change (P.write z).val P.w ≠ 0
    rw [P.write_val z hz,P.monomial_w]
    exact hz
  left_inv' := P.write_read
  right_inv' := P.read_write
  open_source := P.open_source
  open_target := open_cylinder
  continuousOn_toFun := P.read_cont
  continuousOn_invFun := P.write_cont

def overlap (Q : Patch v) := (P.chart.symm.trans Q.chart).source
def transition (Q : Patch v) (z : W) := Q.read (P.write z)

theorem overlap_iff (Q : Patch v) (z : W) :
    z ∈ P.overlap Q ↔ z ∈ cylinder ∧ P.monomial z Q.w ≠ 0 := by
  change z ∈ cylinder ∧ (P.write z).val Q.w ≠ 0 ↔ _
  exact and_congr_right fun h => by rw [P.write_val z h]

theorem analytic_transition (Q : Patch v) (z : W) (hz : z ∈ P.overlap Q) :
    AnalyticAt ℂ (P.transition Q) z := by
  have h := P.write_analytic z hz.1
  have hr (b : Std) : AnalyticAt ℂ (fun y => Q.ratio b (P.write y).val) z :=
    (h _).div ((h _).pow _) (pow_ne_zero _ hz.2)
  apply AnalyticAt.pi (f := fun i y => P.transition Q y i)
  intro i
  fin_cases i
  · exact hr _
  · exact hr _
  · exact h _

def Covering (v : ι → Vec) := ∀ x : target v, ∃ P : Patch v, x ∈ P.source

theorem cover_by (next : ι → ι) (p : ι → Patch v)
    (hi : ∀ i, (p i).i = i) (hj : ∀ i, (p i).j = next i)
    (hg : GoodCone.good v next) (x : target v) : ∃ i, x ∈ (p i).source := by
  obtain ⟨⟨F,hF⟩,a,ha,hn⟩ := x.property
  let u : ℝ × Area.Plane := (a.val.2.2,![a.val.1,a.val.2.1])
  have he (j : ι) : GoodCone.form (v j) u = (ev (v j) a.val : ℝ) := by
    simp [u,GoodCone.form,ev]; ring
  have hu : u ∈ GoodCone.dual v := fun j => by rw [he]; exact_mod_cast a.property j
  have hne : u ≠ 0 := by
    intro e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrFun (congrArg Prod.snd e) 0
    have h₃ := congrFun (congrArg Prod.snd e) 1
    simp [u] at h₁ h₂ h₃
    exact ha (Subtype.ext (Prod.ext h₂ (Prod.ext h₃ h₁)))
  obtain ⟨i,_,_,h⟩ := hg u hu hne
  have hz (j : ι) (h0 : ev (v j) a.val = 0) : 0 ≤ ev (v j) (0-(p i).w.val) := by
    rw [ev_sub]
    rcases h j (by rw [he,h0];simp) with rfl|rfl <;>
      simp [w,hi,hj,ev_left,ev_right,show ∀ k, ev (v k) 0 = 0 by simp [ev]]
  obtain ⟨n,hb⟩ := shift_nonnegative v _ _ a.property hz
  let b : lattice v := ⟨_,hb⟩
  have e : n • a = (p i).w + b := by
    apply Subtype.ext
    change n • a.val = (p i).w.val + (0-(p i).w.val+n • a.val)
    abel
  refine ⟨i,?_⟩
  change x.val (p i).w ≠ 0
  rw [← hF]
  have h' := char_nat F a n
  rw [e,char_add] at h'
  exact left_ne_zero_of_mul (h'.trans_ne (pow_ne_zero n ((hF a).trans_ne hn)))

@[instance_reducible] def analyticSpace (h : Covering v) : ChartedSpace W (target v) where
  atlas := {e | ∃ P : Patch v, e = P.chart}
  chartAt x := (h x).choose.chart
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas _ := ⟨_,rfl⟩

theorem analyticManifold (h : Covering v) :
    letI := analyticSpace h
    IsManifold 𝓘(ℂ,W) ω (target v) := by
  let _ := analyticSpace h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩ y hy
  exact ((P.analytic_transition Q y hy.1).contDiffAt).contDiffWithinAt

namespace Pentagon
open PentagonToric

def patch (i : Fin 5) : Patch ray where
  i := i
  j := nextIndex i
  c := completion i
  hd := adjacent_basis_det i
  hp k h h' := by simpa [h,h',slack] using supports i k
  hc := (show ∀ i, (completion i).2.2 = 0 by decide) i
  hv := height_one

theorem covered : Covering ray := by
  intro x
  obtain ⟨i,hi⟩ := cover_by nextIndex patch (fun i => rfl) (fun i => rfl)
    GoodCone.Pentagon.all_faces x
  exact ⟨patch i,hi⟩

instance : ChartedSpace W (target ray) := analyticSpace covered
theorem manifold : IsManifold 𝓘(ℂ,W) ω (target ray) := analyticManifold covered

end Pentagon

namespace Hexagon
open HexagonToric

def patch (i : Fin 6) : Patch ray where
  i := i
  j := nextIndex i
  c := completion i
  hd := adjacent_basis_det i
  hp k h h' := by simpa [h,h',slack] using supports i k
  hc := (show ∀ i, (completion i).2.2 = 0 by decide) i
  hv := height_one

theorem covered : Covering ray := by
  intro x
  obtain ⟨i,hi⟩ := cover_by nextIndex patch (fun i => rfl) (fun i => rfl)
    GoodCone.Hexagon.all_faces x
  exact ⟨patch i,hi⟩

instance : ChartedSpace W (target ray) := analyticSpace covered
theorem manifold : IsManifold 𝓘(ℂ,W) ω (target ray) := analyticManifold covered

end Hexagon
end Patch
end PolarVolumes.Analytic
