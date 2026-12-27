import Toric.Bend
import Toric.Atoms
import Toric.Reeb

/-! Simultaneous extremality of an arbitrary finite family on one realized cone. -/
noncomputable section
namespace Toric
open PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Area Transverse
open ConeHessian Dynamics Moment Comparison Analytic.Patch
open Sharp RoundTwo.Gen Fwd Fwd.Realization RoundFour
open PolarVolumes.PentagonToric (Vec)
open scoped ENNReal ContDiff Manifold Real Topology Classical IntermediateField
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3500

/-- The direction in the original fan basis has coordinates (3x,3y,3). -/
theorem direction_field (z : Plane) :
    reebField (direction z) = jointField z := by
  apply le_antisymm
  · refine reebField_le.mpr fun i => ?_
    have h3 : (3:ℝ) ∈ jointField z := by exact_mod_cast (jointField z).natCast_mem 3
    fin_cases i
    · exact (jointField z).mul_mem h3 (coord_mem_jointField z 0)
    · exact (jointField z).mul_mem h3 (coord_mem_jointField z 1)
    · exact h3
  · apply jointField_le.mpr
    intro j
    let K := reebField (direction z)
    have h3 : (3:ℝ) ∈ K := coord_mem (direction z) 2
    have hm : 3 * z j ∈ K := by
      fin_cases j
      · exact coord_mem (direction z) 0
      · exact coord_mem (direction z) 1
    have g := K.div_mem hm h3
    rwa [show 3*z j / 3 = z j by ring] at g

/-- One fan, one smooth measured level and one normalized Reeb vector for all h atoms. -/
theorem many_atoms (k h : ℕ) (hk : 1 ≤ k) (hh : 0 < h) :
    ∃ (s : Param k ℤ) (z : Plane) (hs : Strict (Sharp.point s)),
      Sharp.Witness (k+3) (hull (Sharp.point s)) z ∧
      letI := Fwd.linkChart hs
      letI := Fwd.coneChart hs
      ∃ (S : Solution (interior (body (Fwd.ray s) z))) (c : ChartConclusion (Fwd.ray s) z S)
        (hp : ReebSlice.positive (Fwd.ray s) (direction z)) (ν : Measure (Section.level c.choose)),
        letI := Section.levelSpace (Section.potential_data (covered hs) c) hp (covered hs)
        SasakiEinstein c (covered hs) hp (sectionT s) (σ k) ∧
        Geo.Forward.Eligible k (dd c (covered hs) hp) (gg c (covered hs) hp)
          (Fwd.Realization.xx c (covered hs) hp) (ee c (covered hs) hp) (aa c) (direction z) ν ∧
        SimplyConnectedSpace ↥(Section.level c.choose) ∧ P2Link.betti ↥(Section.level c.choose) k ∧
        (ν univ).toReal / π^3 = 2 * RoundTwo.Minimum.area (hull (Sharp.point s)) z / 27 ∧
        Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*k^2+k+1 ∧
        ℚ⟮(ν univ).toReal / π^3⟯ = reebField (direction z) ∧
        reebField (direction z) = jointField z ∧
        ∃ A : Finset Vec, A.Nonempty ∧ A.card = h ∧ ∀ m ∈ A, atom s m ∧
          ℚ⟮delta z m⟯ = reebField (direction z) ∧
          Module.finrank ℚ ℚ⟮delta z m⟯ = 2*k^2+k+1 := by
  obtain ⟨s,z,hs,hw,hT⟩ := tall_minimizer k (2*k^2+k+1+h) hk
  let _ := linkChart hs
  let _ := coneChart hs
  obtain ⟨S,c,hp,se,_,_,_,hsc,hb,ν,hν,he,hv,_,_,hd⟩ := fullLevel hs hw
  let _ := Section.levelSpace (Section.potential_data (covered hs) c) hp (covered hs)
  have hl := Fwd.Realization.identify c (covered hs) hp (equivariant hs) se ν hν he.1.2.2.1
  have hg := Geo.Forward.ofForward hl hsc hb
  obtain ⟨_,hc⟩ := of_eligible hg
  have heq := hc.bound.2.2.2.2.2 hd
  have hf := hc.bound.1
  have hj := direction_field z
  have hdim : Module.finrank ℚ (jointField z) = 2*k^2+k+1 := by
    rw [← hj, ← heq]
    exact hd
  rw [hj] at hf
  obtain ⟨A,hA,hall⟩ := ray_atoms (h := h) s z hk hT hf hdim
  refine ⟨s,z,hs,hw,S,c,hp,ν,se,hg,hsc,hb,hv,hd,heq,hj,A,Finset.card_pos.mp (hA.symm ▸ hh),hA,?_⟩
  intro m hm
  obtain ⟨ha,he',hd'⟩ := hall m hm
  exact ⟨ha, he'.trans hj.symm, hd'⟩

end Toric
