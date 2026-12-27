import Extremal.Coord
noncomputable section
open Set MeasureTheory PolarVolumes.Area RoundTwo P3A P2B Geo Module Matrix
open scoped ENNReal Real Matrix
namespace Extremal
set_option maxHeartbeats 1700000
set_option maxRecDepth 2400
variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}

namespace SliceFrame
variable {L : P6.Dual} (a : SliceFrame L)

def sites (W : Finset (Z 3)) : Set Plane := range (fun n : ↥W => a.pt (ivec n.val))

def body (W : Finset (Z 3)) : Set Plane := convexHull ℝ (a.sites W)

theorem sites_finite : (a.sites W).Finite := finite_range _

theorem sites_rat (x) (hx : x ∈ a.sites W) : Polygon.RationalPoint x := by
  obtain ⟨n,rfl⟩ := hx
  exact a.ratPoint n.val

include a in
theorem ratL (j : Fin 3) : ∃ q : ℚ, (q : ℝ) = Geo.coords L j := by
  refine ⟨(a.Q⁻¹) j 2,?_⟩
  change _ = L (Pi.single j 1)
  rw [← a.charge,comp,a.invQ]
  simp [vecMul,dotProduct,liftQ,Pi.single_apply]

theorem equation (u : Z 3) (hu : L (ivec u) = 1) (v : P6.Dual) :
    FC.height (a.pt (ivec u)) (a.moment v) = v (ivec u) := by
  rw [a.value,hu,one_mul]
  rfl

theorem mem_cone (hl : ∀ n ∈ W, L (ivec n) = 1) (v : P6.Dual) :
    a.moment v ∈ FC.cone (a.body W) ↔ positive W v := by
  rw [body,FC.cone_hull]
  constructor
  · intro h n hn
    rw [← a.equation n (hl n hn) v]
    exact h _ (mem_range_self (f := fun j : ↥W => a.pt (ivec j.val)) ⟨n,hn⟩)
  · rintro h _ ⟨n,rfl⟩
    rw [a.equation n.val (hl n.val n.property)]
    exact h n.val n.property

theorem vertices (g : Polyhedral m b W) (hl : ∀ n ∈ W, L (ivec n) = 1) :
    (a.body W).extremePoints ℝ = a.sites W := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨⟨n,hn⟩,rfl⟩
  obtain ⟨_,_,_,_,q,hq,neg⟩ := g.irredundant n hn
  by_contra miss
  have hc : a.moment q ∈ FC.cone (a.body W) := by
    rw [body, FC.cone_extreme a.sites_finite]
    intro x hx
    obtain ⟨⟨j,hj⟩,rfl⟩ := (show x ∈ a.sites W from extremePoints_convexHull_subset hx)
    have ne : j ≠ n := fun h => miss (by subst j; exact hx)
    rw [a.equation j (hl j hj)]
    exact hq.2 j (Finset.mem_erase.mpr ⟨ne,hj⟩)
  exact neg.not_ge ((a.mem_cone hl q).mp hc n hn)

theorem count (g : Polyhedral m b W) (hl : ∀ n ∈ W, L (ivec n) = 1) :
    Nonempty (Fin W.card ≃ (a.body W).extremePoints ℝ) := by
  rw [a.vertices g hl]
  let u := fun n : ↥W => a.pt (ivec n.val)
  have hi : Function.Injective u := by
    intro i j e
    change a.pt (ivec i.val) = a.pt (ivec j.val) at e
    have hv (v : P6.Dual) : v (ivec i.val) = v (ivec j.val) := by
      rw [← a.equation _ (hl _ i.property),← a.equation _ (hl _ j.property),e]
    apply Subtype.ext
    funext t
    exact Int.cast_injective (α:=ℝ) (hv (ContinuousLinearMap.proj t))
  exact ⟨(Finset.equivFin W).symm.trans (Equiv.ofInjective u hi)⟩

end SliceFrame
end Extremal
