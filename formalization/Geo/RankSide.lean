import Geo.RankJet
import Geo.RankSplit

noncomputable section
open Set P2B P3A Module Submodule Filter Topology
namespace Geo
open P3
variable {X V : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [MulAction T X] [ContinuousSMul T X] [FaithfulSMul T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

namespace Base
variable (d : Base X V)

set_option maxHeartbeats 2000000


/-- In corank one the full stabilizer acts as a primitive circle on the
complex transverse line. There are no residual finite components. -/
theorem side (h : d.isotropic) (hr : finrank ℝ d.K = 1) :
    ConnectedSpace d.H ∧ finrank ℂ d.W = 1 ∧ ∃ B : SideSplit d.H d.K,
      ∀ (k : d.H) (x : V), x ∈ d.W → jet d.A d.p k.val x = (B.e k : ℂ) • x := by
  have wd := (d.transverse_dim h).trans hr
  obtain ⟨D,hd,hm,hc,hf⟩ := d.transverse
  obtain ⟨χ,cont,rot⟩ := lineCharacter D hm hc ⊤ (by rw [finrank_top,wd])
    (fun _ _ _ => trivial)
  have inj : Function.Injective χ := by
    rw [injective_iff_map_eq_one]
    intro k hk
    apply hf
    intro x
    rw [rot k x (by trivial),hk,Circle.coe_one,one_smul]
  have inc (x : d.K) : expV (x : E 3) ∈ d.H := by
    have j := (d.infinitesimal x).mp x.property 1
    have eq : P2B.orbit x 1 = expV (x : E 3) := by funext i; simp [P2B.orbit,expV]
    rwa [eq] at j
  letI : CompactSpace d.H := isCompact_iff_compactSpace.mp (compactStab (G:=T) d.p)
  obtain ⟨e,he,hconn⟩ := circleFull χ cont inj hr inc
  obtain ⟨B,hB⟩ := sideSplit e hr (fun u => (d.infinitesimal u).mpr)
  refine ⟨hconn,wd,B,?_⟩
  intro k x hx
  rw [hB,he,← show (D k ⟨x,hx⟩ : V) = _ from hd k ⟨x,hx⟩,rot k ⟨x,hx⟩ (by trivial)]
  rfl

end Base
end Geo

#print axioms Geo.Base.ranks
#print axioms Geo.Base.infinitesimal
#print axioms Geo.Base.transverse_dim
#print axioms Geo.Base.transverse
#print axioms Geo.Base.free
#print axioms Geo.Base.side
#print axioms Geo.SideSplit.axis
#print axioms Geo.SideSplit.inStabilizer
