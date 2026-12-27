import Results.PlusNeutral
noncomputable section
namespace PolarVolumes.Plus
open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord)
open scoped ContDiff Topology Real Matrix Classical Manifold IntermediateField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 850000

variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : Fan ι) (v : ι → Vec)
    [ChartedSpace Coord (Reduction.Link v)] [ChartedSpace M (Reduction.Punctured v)]
    (nxt : ι → ι) (σ : Reduction.Splitting v) (cov : Covering v) (z : Plane)

/-- Every assertion refers to the same cone potential, action and induced metric. -/
def Witness (r d : ℕ) : Prop :=
  Diagram.LatticeCone F v nxt σ ∧ PolarMinimum F z ∧
    ∃ (S : Solution (interior (body v z))) (c : ChartConclusion v z S)
      (hp : ReebSlice.positive v (direction z)),
      SasakiEinstein c cov hp σ nxt ∧ GeometricMinimum c cov hp ∧
      ActualRank c cov hp r ∧ (∃! ν, ExactVolume c cov hp F d ν)

/-- Dimension five. Vary all finite index types, diagrams, splittings, charts and solutions.
The size index counts the set of extreme points of the given presentation. -/
def Occurs (vertices rank degree : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J) (G : Fan J) (rays : J → Vec)
    (_ : ChartedSpace Coord (Reduction.Link rays))
    (_ : ChartedSpace M (Reduction.Punctured rays))
    (next : J → J) (split : Reduction.Splitting rays) (cover : Covering rays) (w : Plane),
    (G.body.extremePoints ℝ).ncard = vertices ∧
    Witness G rays next split cover w rank degree

variable [Nonempty ι]
theorem occurs {r d : ℕ} (hw : Witness F v nxt σ cov z r d) :
    Occurs (Fintype.card ι) r d := by
  refine ⟨ι,inferInstance,inferInstance,inferInstance,F,v,inferInstance,inferInstance,nxt,σ,cov,z,?_,hw⟩
  rw [F.extreme,Set.ncard_range_of_injective F.inj, Nat.card_eq_fintype_card]

theorem realize (ht : ∀ i, (v i).2.2 = 1)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hg : GoodCone.good v F.next) (fg : AddMonoid.FG (Toric.lattice v))
    (P : Analytic.Patch v) (lat : Diagram.LatticeCone F v nxt σ)
    (sc : SmoothCone v) (eqv : EquivariantBridge σ)
    (hn : range (face (v:=v)) = labels nxt)
    (hb : letI := analyticSpace cov
          ∃ E : Diffeomorph 𝓘(ℝ,M) 𝓘(ℝ,W) (Reduction.Punctured v) (target v) ∞,
            ∀ x : Reduction.coneShell v, (E (mk x)).val = mono v x.val)
    {r d : ℕ} (hm : PolarMinimum F z) (hr : GeneralRank.rankQ (direction z) = r)
    (hi : IsIntegral ℚ (2*F.polarArea z/27))
    (hd : Module.finrank ℚ ℚ⟮2*F.polarArea z/27⟯ = d) :
    Witness F v nxt σ cov z r d := by
  obtain ⟨D⟩ := terminal ht hv hg hm.1 (fun w hw => (hm.2 w hw).1)
  have hp := (ReebSlice.positive_iff F v hv z).mpr hm.1
  let c := from_compact hv ht cov hm.1 D
  have h := neutral c cov hp P F hv hm.1 fg
  have hc := contact_torus c cov hp eqv
  have m := neutral_minimum c cov hp F hv hm h hi hd hc
  obtain ⟨μ,hμ,hu⟩ := m.2.2.1
  refine ⟨lat,hm,_,c,hp,neutral_cone c cov hp F σ h sc eqv nxt hn hb,m,
    actual_rank c cov hp eqv ht hc hr,μ,neutral_volume c cov hp F hv hm.1 h hi hd μ hμ,?_⟩
  exact fun ν hν => hu ν hν.1.2.1

#print axioms realize
#print axioms occurs
end PolarVolumes.Plus
