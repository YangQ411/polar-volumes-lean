import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
open Set
noncomputable section
namespace P2Glue
set_option maxHeartbeats 1000000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Right cancellation for relative endpoint homotopy. -/
theorem cancel {a b c : X} {p q : Path a b} (r : Path b c)
    (h : (p.trans r).Homotopic (q.trans r)) : p.Homotopic q := by
  open Path.Homotopic.Quotient in
    have e := congrArg (fun u => Path.Homotopic.Quotient.trans u (symm (mk r)))
      (Path.Homotopic.Quotient.eq.mpr h)
    rw [mk_trans,mk_trans,trans_assoc,trans_assoc,trans_symm,trans_refl,trans_refl] at e
    exact Path.Homotopic.Quotient.eq.mp e

theorem nullMaps {f : C(X,Y)} {z : Y}
    (F : f.Homotopy (ContinuousMap.const X z)) {a b : X} (p q : Path a b) :
    (p.map f.continuous).Homotopic (q.map f.continuous) := by
  apply cancel (F.evalAt b)
  have h : p.map (ContinuousMap.const X z).continuous =
      q.map (ContinuousMap.const X z).continuous := by ext; rfl
  apply (Path.Homotopic.map_trans_evalAt F p).trans
  rw [h]
  exact (Path.Homotopic.map_trans_evalAt F q).symm

def Small (S : Bool → Set X) {x y : X} (p : Path x y) : Prop :=
  ∃ i, range p ⊆ S i

theorem subdivide (S : Bool → Set X) (op : ∀ i, IsOpen (S i)) (cov : ∀ x, ∃ i, x ∈ S i)
    (P : ∀ ⦃x y : X⦄, Path x y → Prop)
    (small : ∀ ⦃x y⦄ (p : Path x y), Small S p → P p)
    (mul : ∀ ⦃x y z⦄ (p : Path x y) (q : Path y z), P p → P q → P (p.trans q))
    (ht : ∀ ⦃x y⦄ (p q : Path x y), p.Homotopic q → P p → P q)
    {x y : X} (p : Path x y) : P p := by
  obtain ⟨t,t0,mono,⟨N,hN⟩,piece⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' S i)
      (fun i => (op i).preimage p.continuous) (fun a _ => mem_iUnion.mpr (cov (p a)))
  have h : ∀ m, P (p.subpath 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [t0,Path.subpath_self]
      obtain ⟨i,hi⟩ := cov (p 0)
      apply small
      exact ⟨i,by rintro _ ⟨u,rfl⟩; exact hi⟩
    | succ m ih =>
      apply ht _ _ (Path.Homotopic.subpath_trans_subpath p 0 (t m) (t (m+1)))
      apply mul _ _ ih
      apply small
      obtain ⟨i,hi⟩ := piece m
      refine ⟨i,?_⟩
      rw [Path.range_subpath_of_le p _ _ (mono (Nat.le_succ m))]
      exact image_subset_iff.mpr hi
  have hh := h N
  rw [hN N le_rfl,Path.subpath_zero_one] at hh
  have castP {a b c d : X} (q : Path a b) (e : c = a) (l : d = b) :
      P (q.cast e l) → P q := by subst c; subst d; exact id
  exact castP p p.source p.target hh

theorem cover (S : Bool → Set X) (op : ∀ i, IsOpen (S i)) (cov : ∀ x, ∃ i, x ∈ S i)
    (conn : ∀ i, IsPathConnected (S i)) (both : IsPathConnected (S false ∩ S true))
    (thin : ∀ i, ∀ ⦃x y⦄ (p q : Path x y), range p ⊆ S i → range q ⊆ S i → p.Homotopic q) :
    SimplyConnectedSpace X := by
  obtain ⟨o,ho⟩ := both.nonempty
  have mem : ∀ i, o ∈ S i := by rintro (_|_); exact ho.1; exact ho.2
  have get (x : X) (i : Bool) (hi : x ∈ S i) : ∃ p : Path o x, range p ⊆ S i := by
    obtain ⟨p,h⟩ := (conn i).joinedIn o (mem i) x hi
    exact ⟨p,range_subset_iff.mpr h⟩
  have choose (x : X) : ∃ p : Path o x, Small S p := by
    obtain ⟨i,h⟩ := cov x
    obtain ⟨p,hp⟩ := get x i h
    exact ⟨p,i,hp⟩
  have unique {x : X} (p q : Path o x) (hp : Small S p) (hq : Small S q) :
      p.Homotopic q := by
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    by_cases eq : i = j
    · subst j; exact thin i p q hi hj
    have xi : x ∈ S i := hi ⟨1,p.target⟩
    have xj : x ∈ S j := hj ⟨1,q.target⟩
    have hx : x ∈ S false ∩ S true := by cases i <;> cases j <;> simp_all
    obtain ⟨r,hr⟩ := both.joinedIn o ho x hx
    have hr' (l : Bool) : range r ⊆ S l := by
      rintro _ ⟨t,rfl⟩
      cases l
      · exact (hr t).1
      · exact (hr t).2
    exact (thin i p r hi (hr' i)).trans (thin j r q (hr' j) hj)
  let P : ∀ ⦃x y : X⦄, Path x y → Prop := fun {x y} p =>
    ∀ (a : Path o x) (b : Path o y), Small S a → Small S b → (a.trans p).Homotopic b
  have all : ∀ {x y} (p : Path x y), P p := by
    intro x y p
    refine subdivide S op cov P ?_ ?_ ?_ p
    · rintro x' y' q ⟨i,h⟩ a b ha hb
      obtain ⟨r,hr⟩ := get x' i (h ⟨0,q.source⟩)
      apply ((unique a r ha ⟨i,hr⟩).hcomp (.refl q)).trans
      exact unique _ b ⟨i,by rw [Path.trans_range]; exact union_subset hr h⟩ hb
    · intro x' y' z' f g hf hg a b ha hb
      obtain ⟨c,hc⟩ := choose y'
      exact (Path.Homotopic.trans_assoc a f g).symm.trans
        (((hf a c ha hc).hcomp (.refl g)).trans (hg c b hc hb))
    · intro x' y' f g h hf a b ha hb
      exact ((Path.Homotopic.refl a).hcomp h.symm).trans (hf a b ha hb)
  apply simply_connected_iff_paths_homotopic'.mpr
  constructor
  · exact pathConnectedSpace_iff_univ.mpr ⟨o,trivial,fun x _ =>
      ⟨(choose x).choose, fun _ => trivial⟩⟩
  intro x y p q
  obtain ⟨a,ha⟩ := choose x
  obtain ⟨b,hb⟩ := choose y
  have h := (all p a b ha hb).trans (all q a b ha hb).symm
  have d := (Path.Homotopic.refl a.symm).hcomp h
  have l (f : Path x y) : (a.symm.trans (a.trans f)).Homotopic f :=
    (Path.Homotopic.trans_assoc a.symm a f).symm.trans
      (((Path.Homotopic.symm_trans a).hcomp (.refl f)).trans (Path.Homotopic.refl_trans f))
  exact (l p).symm.trans (d.trans (l q))

#check cancel
#print axioms cancel
#check nullMaps
#print axioms nullMaps
#check Small
#print axioms Small
#check subdivide
#print axioms subdivide
#check cover
#print axioms cover
end P2Glue
