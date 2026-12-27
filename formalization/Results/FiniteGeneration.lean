import Results.FaceMonoid
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.FiniteType

noncomputable section
namespace PolarVolumes.Toric
open PentagonToric (Vec det)
variable {ι : Type} [Fintype ι] (v : ι → Vec)

def evaluation (a : lattice v) (i : ι) := (ev (v i) a.val).toNat

omit [Fintype ι] in
theorem evaluation_inj (i j k : ι) (h : det (v i) (v j) (v k) = 1) :
    Function.Injective (evaluation v) := by
  intro a b hab
  apply localizeAt_inj v i j _ h
  have e : ev (v k) a.val = ev (v k) b.val := by
    have ha := a.property k
    have hb := b.property k
    have hk := congrFun hab k
    unfold evaluation at hk
    omega
  exact Prod.ext (congrFun hab i) (Prod.ext (congrFun hab j) e)

/-- Dickson's lemma on tuples of nonnegative evaluations gives a finite
antichain of minimal nonzero lattice points. Subtraction of a dominated
point stays inside the monoid and decreases the tuple strictly. -/
theorem lattice_fg (i j k : ι) (h : det (v i) (v j) (v k) = 1) :
    AddMonoid.FG (lattice v) := by
  classical
  let S := evaluation v '' {a : lattice v | a ≠ 0}
  let M := {b : ι → ℕ | Minimal (fun t => t ∈ S) b}
  have hanti : IsAntichain (· ≤ ·) M := by
    intro a ha b hb hn le
    exact hn (le_antisymm le (hb.2 ha.1 le))
  have hfin := WellQuasiOrderedLE.finite_of_isAntichain hanti
  have inj := evaluation_inj v i j k h
  have hf := hfin.preimage inj.injOn
  refine AddMonoid.isAddFG_iff.mpr ⟨hf.toFinset,(AddSubmonoid.eq_top_iff' _).mpr ?_⟩
  let G := AddSubmonoid.closure (hf.toFinset : Set (lattice v))
  have all (t : ι → ℕ) : ∀ x : lattice v, evaluation v x = t → x ∈ G := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      rintro x rfl
      by_cases hx : x = 0
      · rw [hx]; exact G.zero_mem
      have hxs : evaluation v x ∈ S := ⟨x,hx,rfl⟩
      obtain ⟨b,ble,hb⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hxs
      obtain ⟨a,ha,rfl⟩ := hb.1
      have hg : a ∈ G := AddSubmonoid.subset_closure (hf.mem_toFinset.mpr hb)
      have hc (l : ι) : ev (v l) a.val ≤ ev (v l) x.val := by
        have hm := ble l
        have e := Int.ofNat_le.mpr hm
        change ((ev (v l) a.val).toNat : ℤ) ≤ (ev (v l) x.val).toNat at e
        rwa [Int.toNat_of_nonneg (a.property l),Int.toNat_of_nonneg (x.property l)] at e
      let z : lattice v := ⟨x.val - a.val, fun l => by rw [ev_sub]; exact sub_nonneg.mpr (hc l)⟩
      have he : a + z = x := Subtype.ext (add_sub_cancel _ _)
      have hz : evaluation v z < evaluation v x := by
        apply lt_of_le_of_ne
        · intro l
          change (ev (v l) (x.val-a.val)).toNat ≤ _
          rw [ev_sub]
          exact Int.toNat_le_toNat (sub_le_self _ (a.property l))
        · intro eq
          have e := inj eq
          rw [e] at he
          exact ha (add_right_cancel (he.trans (zero_add _).symm))
      exact he ▸ G.add_mem hg (ih _ hz z rfl)
  exact fun x => all _ x rfl

open PentagonToric in
theorem pentagon_fg :
    AddMonoid.FG (lattice ray) ∧ Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ (lattice ray)) := by
  let h := lattice_fg ray 0 1 2 full_basis_det
  exact ⟨h,AddMonoidAlgebra.finiteType_of_fg ℂ _⟩

open HexagonToric in
theorem hexagon_fg :
    AddMonoid.FG (lattice ray) ∧ Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ (lattice ray)) := by
  let h := lattice_fg ray 0 1 2 full_basis_det
  exact ⟨h,AddMonoidAlgebra.finiteType_of_fg ℂ _⟩
end PolarVolumes.Toric
