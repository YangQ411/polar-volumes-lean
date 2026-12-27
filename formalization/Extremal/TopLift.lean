import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/- Lifting a contraction on an open stratum using a cover of its compact closure. -/
noncomputable section
namespace Extremal.Chart
open Set Topology Filter
set_option maxHeartbeats 1400000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transport a free point within a local patch. -/
def Move (m : Y → X) (V O : Set X) : Prop :=
  ∃ L : Y × X → Y, ContinuousOn L ((m ⁻¹' (V ∩ O)) ×ˢ (V ∩ O)) ∧
    (∀ y, m y ∈ V ∩ O → L (y,m y) = y) ∧
    ∀ y, m y ∈ V ∩ O → ∀ x ∈ V ∩ O, m (L (y,x)) = x

def Lift (m : Y → X) (V : Set X) (H : X × ℝ → X) (f : X → ℝ) :=
  ∃ g : V → Y, Continuous g ∧ ∀ x, m (g x) = H (x.val, f x)

variable {m : Y → X} {V : Set X} {H : X × ℝ → X}

def Advance (m : Y → X) (V : Set X) (H : X × ℝ → X)
    (t ε : ℝ) (A : Set X) : Prop :=
  ∀ δ ≤ ε,
  ∀ d ∈ Icc (0:ℝ) 1, |d - t| < δ →
  ∀ f : X → ℝ, Continuous f → (∀ x, f x ∈ Icc 0 1) → (∀ x, |f x - t| < δ) →
  Lift m V H f → ∃ g : X → ℝ, Continuous g ∧ (∀ x, g x ∈ Icc 0 1) ∧
    (∀ x, |g x - t| < δ) ∧ Lift m V H g ∧
    (∀ x ∈ A, g x = d) ∧ ∀ x, f x = d → g x = d

theorem advance_here [LocallyCompactSpace X] [RegularSpace X] [T2Space X]
    (ch : Continuous H) (hv : ∀ x ∈ V, ∀ s ∈ Icc (0:ℝ) 1, H (x,s) ∈ V)
    {t : ℝ} {x : X} {O : Set X} (op : IsOpen O) (mem : H (x,t) ∈ O)
    (move : Move m V O) :
    ∃ A ∈ 𝓝 x, ∃ ε > 0, Advance m V H t ε A := by
  classical
  obtain ⟨L,cL,idL,vL⟩ := move
  obtain ⟨U,hu,T,ht,hut⟩ := mem_nhds_prod_iff.mp (ch.continuousAt (op.mem_nhds mem))
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨U₀,subU,opU,hU⟩ := mem_nhds_iff.mp hu
  obtain ⟨A,oa,aa,sa,ca⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := x)) opU
      (singleton_subset_iff.mpr hU)
  obtain ⟨w,one,_,sw,vw⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen ca opU sa
  refine ⟨closure A,mem_of_superset (oa.mem_nhds (aa (mem_singleton x))) subset_closure,ε,hε,?_⟩
  intro δ hδ d hd ed f cf hf ef lf
  let g (z : X) := (1 - w z) * f z + w z * d
  have cg : Continuous g := by unfold g; fun_prop
  have hg (z : X) : g z ∈ Icc 0 1 := by
    have h := (convex_Icc (𝕜 := ℝ) 0 1) (hf z) hd
      (sub_nonneg.mpr (vw z).2) (vw z).1 (sub_add_cancel 1 (w z))
    exact h
  have eg (z : X) : |g z - t| < δ := by
    have hf' := abs_lt.mp (ef z)
    have hd' := abs_lt.mp ed
    have h := (convex_Ioo (𝕜 := ℝ) (t-δ) (t+δ))
      (show f z ∈ Ioo (t-δ) (t+δ) from ⟨by linarith,by linarith⟩)
      (show d ∈ Ioo (t-δ) (t+δ) from ⟨by linarith,by linarith⟩)
      (sub_nonneg.mpr (vw z).2) (vw z).1 (sub_add_cancel 1 (w z))
    change g z ∈ Ioo (t-δ) (t+δ) at h
    exact abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨g,cg,hg,eg,?_,fun z hz => by simp [g,show w z = 1 from one hz],
    fun z hz => by unfold g; rw [hz]; ring⟩
  obtain ⟨a,ha,ea⟩ := lf
  let b : V → Y := fun z => if z.val ∈ U₀ then L (a z,H (z.val,g z.val)) else a z
  have g0 (z : X) (hz : z ∉ tsupport w) : g z = f z := by
    have zw : w z = 0 := by
      by_contra he
      exact hz (subset_closure (show z ∈ Function.support w from he))
    simp [g,zw]
  have hits (z : V) (hz : z.val ∈ U₀) :
      m (a z) ∈ V ∩ O ∧ H (z.val,g z.val) ∈ V ∩ O := by
    rw [ea]
    exact ⟨⟨hv _ z.property _ (hf _),hut ⟨subU hz,sub (by
      rw [Metric.mem_ball,Real.dist_eq]; exact lt_of_lt_of_le (ef _) hδ)⟩⟩,
      ⟨hv _ z.property _ (hg _),hut ⟨subU hz,sub (by
      rw [Metric.mem_ball,Real.dist_eq]; exact lt_of_lt_of_le (eg _) hδ)⟩⟩⟩
  have eq (z : V) (hz : z.val ∉ tsupport w) : b z = a z := by
    unfold b
    split
    · next he => rw [g0 _ hz,← ea]; exact idL _ (hits _ he).1
    · rfl
  refine ⟨b,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro z
    by_cases he : z.val ∈ U₀
    · have hh : Continuous (fun z : V => (a z,H (z.val,g z.val))) :=
        ha.prodMk (ch.comp (continuous_subtype_val.prodMk (cg.comp continuous_subtype_val)))
      have co : ContinuousOn b (Subtype.val ⁻¹' U₀) := by
        refine (cL.comp hh.continuousOn (fun z h => hits z h)).congr ?_
        intro u hu
        exact ite_eq_left hu
      exact co.continuousAt ((opU.preimage continuous_subtype_val).mem_nhds he)
    · have ht' : z.val ∈ (tsupport w)ᶜ := fun hm => he (sw hm)
      have co : ContinuousOn b (Subtype.val ⁻¹' (tsupport w)ᶜ) :=
        ha.continuousOn.congr (fun x hx => eq x hx)
      exact co.continuousAt (((isClosed_tsupport w).isOpen_compl.preimage
        continuous_subtype_val).mem_nhds ht')
  · intro z
    by_cases he : z.val ∈ U₀
    · unfold b; rw [ite_eq_left he]; exact vL _ (hits _ he).1 _ (hits _ he).2
    · rw [eq _ (fun h => he (sw h)),g0 _ (fun h => he (sw h)),ea]

theorem advance_all [LocallyCompactSpace X] [RegularSpace X] [T2Space X]
    (ch : Continuous H) (hv : ∀ x ∈ V, ∀ s ∈ Icc (0:ℝ) 1, H (x,s) ∈ V)
    {K : Set X} (hk : IsCompact K) {t : ℝ}
    (localMove : ∀ x ∈ K, ∃ O, IsOpen O ∧ H (x,t) ∈ O ∧ Move m V O) :
    ∃ ε > 0, Advance m V H t ε K := by
  apply hk.induction_on (p := fun A => ∃ ε > 0, Advance m V H t ε A)
  · refine ⟨1,one_pos,?_⟩
    intro δ he d hd ed f cf hf ef lf
    exact ⟨f,cf,hf,ef,lf,by simp,fun _ => id⟩
  · rintro A B sub ⟨ε,he,h⟩
    refine ⟨ε,he,?_⟩
    intro δ e d hd ed f cf hf ef lf
    obtain ⟨g,cg,hg,eg,lg,onB,keep⟩ := h δ e d hd ed f cf hf ef lf
    exact ⟨g,cg,hg,eg,lg,fun x hx => onB x (sub hx),keep⟩
  · rintro A B ⟨ε,he,e⟩ ⟨δ,hd,d⟩
    refine ⟨min ε δ,lt_min he hd,?_⟩
    intro r h q hq eq f cf hf ef lf
    obtain ⟨g,cg,hg,eg,lg,onA,ka⟩ := e r (le_min_iff.mp h).1 q hq eq f cf hf ef lf
    obtain ⟨j,cj,hj,ej,lj,onB,kb⟩ := d r (le_min_iff.mp h).2 q hq eq g cg hg eg lg
    refine ⟨j,cj,hj,ej,lj,?_,fun x hx => kb x (ka x hx)⟩
    rintro x (ha|hb)
    · exact kb x (onA x ha)
    · exact onB x hb
  · intro x hx
    obtain ⟨O,ho,mem,mv⟩ := localMove x hx
    obtain ⟨A,hA,w⟩ := advance_here ch hv ho mem mv
    exact ⟨A,mem_nhdsWithin_of_mem_nhds hA,w⟩

open scoped unitInterval in
theorem section_of_contraction [LocallyCompactSpace X] [RegularSpace X] [T2Space X]
    {K : Set X} (hk : IsCompact K) (sub : V ⊆ K)
    (ch : Continuous H) (hv : ∀ x ∈ V, ∀ s ∈ Icc (0:ℝ) 1, H (x,s) ∈ V)
    (mov : ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) 1, ∃ O, IsOpen O ∧ H (x,t) ∈ O ∧ Move m V O)
    (at0 : ∃ y, ∀ x ∈ V, H (x,0) = m y)
    (at1 : ∀ x ∈ V, H (x,1) = x) :
    ∃ g : V → Y, Continuous g ∧ ∀ x, m (g x) = x.val := by
  let S : Set I := {u | Lift m V H (fun _ => u.val)}
  have same (t : I) : ∃ U ∈ 𝓝 t, ∀ s ∈ U, s ∈ S ↔ t ∈ S := by
    obtain ⟨ε,hε,e⟩ := advance_all ch hv hk (t := t.val) (fun x h => mov x h _ t.property)
    have step (a d : I) (ea : |a.val - t.val| < ε) (ed : |d.val - t.val| < ε)
        (ha : a ∈ S) : d ∈ S := by
      obtain ⟨f,_,_,_,⟨g,cg,hg⟩,eq,_⟩ := e ε le_rfl d.val d.property ed (fun _ => a.val)
        continuous_const (fun _ => a.property) (fun _ => ea) ha
      refine ⟨g,cg,?_⟩
      intro x
      rw [hg,eq _ (sub x.property)]
    have zero : |t.val - t.val| < ε := by simpa
    refine ⟨{s | |s.val - t.val| < ε},(isOpen_lt
      ((continuous_subtype_val.sub continuous_const).abs) continuous_const).mem_nhds zero,
      fun s hs => ⟨step s t hs zero,step t s zero hs⟩⟩
  have cl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      obtain ⟨U,hU,he⟩ := same t
      exact mem_of_superset hU (fun s hs ha => ht ((he s hs).mp ha))
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      obtain ⟨U,hU,he⟩ := same t
      exact mem_of_superset hU (fun s hs => (he s hs).mpr ht)
  have start : (0 : I) ∈ S := by
    obtain ⟨y,hy⟩ := at0
    exact ⟨fun _ => y,continuous_const,fun x => (hy _ x.property).symm⟩
  have last : (1 : I) ∈ S := by
    rcases isClopen_iff.mp cl with e|e
    · simp [e] at start
    · simp [e]
  obtain ⟨g,cg,hg⟩ := last
  exact ⟨g,cg,fun x => (hg x).trans (at1 _ x.property)⟩
end Extremal.Chart
#print axioms Extremal.Chart.section_of_contraction
noncomputable section
namespace Extremal.Chart
open Set Topology Filter
set_option maxHeartbeats 1600000

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] [TopologicalSpace G] [CompactSpace G] [MulAction G Y]
  [ContinuousSMul G Y] [T2Space Y]

/-- Phase difference on free pairs in one orbit. -/
def offset (G : Type) [Group G] [MulAction G Y] (p : Y × Y) : G :=
  Classical.epsilon fun g : G => g • p.1 = p.2

structure Orbit (G : Type) [Group G] [MulAction G Y] (m : Y → X) (V : Set X) : Prop where
  cont : Continuous m
  surj : V ⊆ range m
  stable : ∀ g : G, ∀ y, m (g • y) = m y
  trans : ∀ y z, m y = m z → ∃ g : G, g • y = z
  free : ∀ y, m y ∈ V → ∀ g : G, g • y = y → g = 1

variable {m : Y → X} {V : Set X} (o : Orbit G m V)
include o
theorem good (y z : Y) (h : m y = m z) : offset G (y,z) • y = z :=
  Classical.epsilon_spec (o.trans y z h)

theorem one (y : Y) (hy : m y ∈ V) : offset G (y,y) = 1 :=
  o.free y hy _ (good o y y rfl)

theorem unique (y z : Y) (hy : m y ∈ V) (g : G) (h : g • y = z) :
    offset G (y,z) = g := by
  subst z
  apply (inv_mul_eq_one.mp _).symm
  apply o.free _ hy
  rw [mul_smul, good o y (g • y) (o.stable _ _).symm, inv_smul_smul]

def rel (m : Y → X) (V : Set X) : Set (Y × Y) :=
  {p | m p.1 ∈ V ∧ m p.1 = m p.2}

theorem continuous_offset : ContinuousOn (offset G) (rel m V) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_isClosed.mpr
  intro s cs
  let K : Set (↥(rel m V) × G) := {p | p.2 ∈ s ∧ p.2 • p.1.val.1 = p.1.val.2}
  have ck : IsClosed K := (cs.preimage continuous_snd).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
  have he : (rel m V).domRestrict (offset G) ⁻¹' s = Prod.fst '' K := by
    ext p
    constructor
    · intro h
      exact ⟨(p,offset G p.val),⟨h,good o _ _ p.property.2⟩,rfl⟩
    · rintro ⟨⟨q,g⟩,⟨hg,he⟩,rfl⟩
      change offset G (q.val.1,q.val.2) ∈ s
      rw [unique o _ _ q.property.1 g he]
      exact hg
  exact he.symm ▸ isClosedMap_fst_of_compactSpace K ck
theorem section_move {O : Set X} (s : X → Y) (cs : ContinuousOn s (V ∩ O))
    (hs : ∀ x ∈ V ∩ O, m (s x) = x) : Move m V O := by
  let L := fun p : Y × X => (offset G (s (m p.1),p.1)) • s p.2
  refine ⟨L,?_,?_,?_⟩
  · let S := (m ⁻¹' (V ∩ O)) ×ˢ (V ∩ O)
    have cp : ContinuousOn (fun p : Y × X => (s (m p.1),p.1)) S :=
      (cs.comp (s := S) (o.cont.comp continuous_fst).continuousOn (fun _ h => h.1)).prodMk
        continuous_fst.continuousOn
    exact ((continuous_offset o).comp cp (fun p h =>
      ⟨(hs _ h.1).symm ▸ (show m p.1 ∈ V from h.1.1),hs _ h.1⟩)).smul
      (cs.comp (s := S) continuous_snd.continuousOn (fun _ h => h.2))
  · exact fun y hy => good o _ _ (hs _ hy)
  · intro y _ x hx
    exact (o.stable _ _).trans (hs _ hx)

theorem gauge {y : Y} {U : Set Y} (op : IsOpen U) (hy : y ∈ U)
    (hm : ∀ x : Y, ∀ N ∈ 𝓝 x, m '' N ∈ 𝓝[range m] (m x))
    (s : Y → Y) (cs : ContinuousOn s U)
    (hs : ∀ x ∈ U, m (s x) = m x)
    (inv : ∀ g : G, ∀ x ∈ U, s (g • x) = s x) :
    ∃ O, IsOpen O ∧ m y ∈ O ∧ Move m V O := by
  obtain ⟨O,hO,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hm y U (op.mem_nhds hy))
  obtain ⟨A,hA,oa,ma⟩ := mem_nhds_iff.mp hO
  let _ : Nonempty Y := ⟨y⟩
  let f (v : X) := s (Classical.epsilon fun x => m x = v)
  have eq (x : Y) (hx : x ∈ U) : f (m x) = s x := by
    have e : m (Classical.epsilon fun z => m z = m x) = m x :=
      Classical.epsilon_spec (show ∃ z, m z = m x from ⟨x,rfl⟩)
    obtain ⟨g,hg⟩ := o.trans _ _ e.symm
    unfold f
    rw [← hg]
    exact inv g x hx
  refine ⟨A,oa,ma,section_move o f ?_ ?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := hsub ⟨hA hv.2,o.surj hv.1⟩
    apply tendsto_def.mpr
    intro t ht
    rw [eq x hx] at ht
    have he : m '' (U ∩ s ⁻¹' t) ∈ 𝓝[range m] (m x) :=
      hm x _ (inter_mem (op.mem_nhds hx) ((cs.continuousAt (op.mem_nhds hx)) ht))
    apply mem_of_superset (nhdsWithin_mono _ (inter_subset_left.trans o.surj) he)
    rintro _ ⟨z,⟨hz,ht'⟩,rfl⟩
    change f (m z) ∈ t
    rw [eq _ hz]
    exact ht'
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := hsub ⟨hA hv.2,o.surj hv.1⟩
    rw [eq x hx,hs x hx]

theorem phases (s : V → Y) (cs : Continuous s) (hs : ∀ x, m (s x) = x.val) :
    ∃ P : Y → G, ContinuousOn P (m ⁻¹' V) ∧
      ∀ g : G, ∀ y : Y, m y ∈ V → P (g • y) = g * P y := by
  classical
  let P (y : Y) : G := if h : m y ∈ V then offset G (s ⟨m y,h⟩,y) else 1
  have ph (y) (hy : m y ∈ V) : P y = offset G (s ⟨m y,hy⟩,y) := dite_eq_left hy
  refine ⟨P,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let z (x : ↥(m ⁻¹' V)) : V := ⟨m x.val,x.property⟩
    have cz : Continuous z := (o.cont.comp continuous_subtype_val).subtype_mk _
    have cp : Continuous (fun x : ↥(m ⁻¹' V) => (s (z x),x.val)) :=
      (cs.comp cz).prodMk continuous_subtype_val
    refine ((continuous_offset o).comp_continuous cp (fun x =>
      ⟨by change m (s (z x)) ∈ V; rw [hs]; exact (z x).property,hs (z x)⟩)).congr ?_
    intro x
    exact (ph x.val x.property).symm
  · intro g y hy
    have h : m (g • y) ∈ V := by rwa [o.stable]
    rw [ph _ h,ph _ hy,show (⟨m (g • y),h⟩ : V) = ⟨m y,hy⟩ from Subtype.ext (o.stable g y)]
    apply unique o _ _ (by rw [hs]; exact hy)
    rw [mul_smul,good o _ _ (hs ⟨m y,hy⟩)]

end Extremal.Chart
#print axioms Extremal.Chart.phases
