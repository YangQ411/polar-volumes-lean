import Geo.RankAll
import Translate

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff

namespace Geo.Extend

variable {X V D : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {d : Base X V} {e : OpenPartialHomeomorph X V} {n : ℕ}

/-- The section uses zero as its centre, before replacing its parameters
with moment coordinates. -/
def disk (L : D →L[ℝ] V) (e : OpenPartialHomeomorph X V) (z : D) := e.symm (L z)

def slice (F : (E n × D) ≃L[ℝ] V) : D →L[ℝ] V :=
  F.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (E n) D)

theorem slice_eq (F : (E n × D) ≃L[ℝ] V) (z : D) : slice F z = F (0,z) := rfl

theorem disk_zero (L : D →L[ℝ] V) (he : Good d.p e) : disk L e 0 = d.p := by
  rw [disk,map_zero,← he.zero,e.left_inv he.mem]

theorem near (L : D →L[ℝ] V) (he : Good d.p e) :
    ∃ R : ℝ, 0 < R ∧ MapsTo L (Metric.ball 0 R) e.target := by
  exact Metric.mem_nhds_iff.mp ((e.open_target.preimage L.continuous).mem_nhds
    (show (0:D) ∈ L ⁻¹' e.target by
      rw [mem_preimage,map_zero,← he.zero]; exact e.map_source he.mem))

variable {S H Y A : Type*} [TopologicalSpace S] [Group S] [Group H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace A]
  [ChartedSpace A S] {I : ModelWithCorners ℝ Y A} (s : T ≃* S × H) (L : D →L[ℝ] V)
local notation "M" => I.prod 𝓘(ℝ,D)
local notation "o" => ((1:S),(0:D))

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 3000

theorem motionSmooth (he : Good d.p e)
    (hs : ContMDiff (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun z : S × X => s.symm (z.1,1) • z.2)) :
    ∃ U : Set (S × D), IsOpen U ∧ o ∈ U ∧
      ContMDiffOn M 𝓘(ℝ,V) ∞ (P4.extend s (disk L e)) U := by
  obtain ⟨r,hr,h⟩ := near L he
  let U : Set (S × D) := Prod.snd ⁻¹' Metric.ball (0:D) r
  refine ⟨U,Metric.isOpen_ball.preimage continuous_snd,
    (show (0:D) ∈ Metric.ball (0:D) r from Metric.mem_ball_self hr),?_⟩
  have hσ : ContMDiffOn M 𝓘(ℝ,V) ∞ (fun x => disk L e x.2) U :=
    he.bw.comp (L.contDiff.contMDiff.comp contMDiff_snd).contMDiffOn (fun _ hx => h hx)
  exact hs.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk hσ)

theorem orbitColumn (he : Good d.p e) (hc : d.A.c d.p = chartAt V d.p)
    {F : S × D → X} (hf : MDifferentiableAt M 𝓘(ℝ,V) F o)
    (hF : F = P4.extend s (disk L e)) (v : E 3)
    (path : ℝ → S) (hs : ContMDiff 𝓘(ℝ,ℝ) I ∞ path)
    (hz : path 0 = 1) (ht : ∀ t, s.symm (path t,1) = P2B.orbit v t) :
    ∃ u : Y × D, mfderiv M 𝓘(ℝ,V) F o u = d.v v := by
  let γ : ℝ → S × D := fun t => (path t,0)
  have h : MDifferentiableAt 𝓘(ℝ,ℝ) M γ 0 :=
    (hs.prodMk (contMDiff_const (c := (0:D)))).mdifferentiableAt (by simp)
  have h0 : γ 0 = o := by simp [γ,hz]
  have hp : (F ∘ γ) 0 = d.p := by
    rw [Function.comp_apply,h0,hF]
    change s.symm 1 • disk L e 0 = _
    rw [map_one,one_smul,disk_zero L he]
  refine ⟨mfderiv 𝓘(ℝ,ℝ) M γ 0 (1 : ℝ), ?_⟩
  have eq := mfderiv_comp_apply_of_eq 0 hf h h0 (1 : ℝ)
  have hh := hf.comp_of_eq 0 h h0
  rw [← eq,hh.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    writtenInExtChartAt,hp]
  have vel := d.velocity v
  rw [hc] at vel
  have q : F ∘ γ = fun t => P2B.orbit v t • d.p := by
    funext t
    simp only [Function.comp_apply,hF,γ,P4.extend,ht,disk_zero L he]
  change fderiv ℝ (⇑(chartAt V d.p) ∘ (F ∘ γ)) 0 1 = _
  rw [q]
  change fderiv ℝ (fun t => chartAt V d.p (P2B.orbit v t • d.p)) 0 1 = _
  rw [vel.hasFDerivAt.fderiv]
  exact one_smul _ _

theorem diskColumn (he : Good d.p e)
    {F : S × D → X} (hf : MDifferentiableAt M 𝓘(ℝ,V) F o)
    (hF : F = P4.extend s (disk L e)) (z : D) :
    ∃ u : Y × D, mfderiv M 𝓘(ℝ,V) F o u = L z := by
  let cross : D → S × D := fun z => (1,z)
  have h : MDifferentiableAt 𝓘(ℝ,D) M cross 0 :=
    ((contMDiff_const (c := (1 : S)) (n := ∞)).prodMk contMDiff_id).mdifferentiableAt
      (by simp)
  have hz : cross 0 = o := rfl
  have q : F ∘ cross = disk L e := by
    funext v
    rw [Function.comp_apply,hF]
    change s.symm 1 • disk L e v = _
    rw [map_one,one_smul]
  have hp : (F ∘ cross) 0 = d.p := by rw [q,disk_zero L he]
  refine ⟨mfderiv 𝓘(ℝ,D) M cross 0 z, ?_⟩
  have eq := mfderiv_comp_apply_of_eq 0 hf h hz z
  have hh := hf.comp_of_eq 0 h hz
  have eq' := mfderiv_comp_apply_of_eq 0 he.der.mdifferentiableAt hh hp z
  rw [he.der.mfderiv] at eq'
  rw [← eq]
  refine eq'.symm.trans ?_
  obtain ⟨r,hr,hm⟩ := near L he
  have hf' : HasFDerivAt (e ∘ F ∘ cross) L 0 := by
    apply L.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:D) hr] with v hv
    rw [q]
    exact e.right_inv (hm hv)
  rw [mfderiv_eq_fderiv,hf'.fderiv]
  rfl

theorem localOrbit [IsManifold 𝓘(ℝ,V) ∞ X] [IsManifold I ∞ S] [I.Boundaryless]
    [CompleteSpace Y] [CompleteSpace D] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ D]
    (he : Good d.p e) (hc : d.A.c d.p = chartAt V d.p)
    (hs : ContMDiff (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun z : S × X => s.symm (z.1,1) • z.2))
    (hd : finrank ℝ Y = n)
    (F : (E n × D) ≃L[ℝ] V) (j : E n → E 3)
    (formula : ∀ x y, F (x,y) = d.v (j x) + slice F y)
    (paths : ∀ x, ∃ path : ℝ → S, ContMDiff 𝓘(ℝ,ℝ) I ∞ path ∧
      path 0 = 1 ∧ ∀ t, s.symm (path t,1) = P2B.orbit (j x) t) :
    IsLocalDiffeomorphAt M 𝓘(ℝ,V) ∞
      (P4.extend s (disk (slice F) e)) o := by
  let : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  obtain ⟨U,hU,hx,hU'⟩ := motionSmooth s (slice F) he hs
  let f := P4.extend s (disk (slice F) e)
  have hf : MDifferentiableAt M 𝓘(ℝ,V) f o :=
    (hU'.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  let A' : (Y × D) →L[ℝ] V := mfderiv M 𝓘(ℝ,V) f o
  have surj : Function.Surjective A' := by
    intro y
    obtain ⟨⟨x,z⟩,rfl⟩ := F.surjective y
    obtain ⟨path,hp,hz,ht⟩ := paths x
    obtain ⟨u,hu⟩ := orbitColumn s (slice F) he hc hf rfl (j x) path hp hz ht
    obtain ⟨v,hv⟩ := diskColumn s (slice F) he hf rfl z
    change A' u = _ at hu
    change A' v = _ at hv
    exact ⟨u+v,by rw [map_add,hu,hv,formula]⟩
  have heq : finrank ℝ (Y × D) = finrank ℝ V := by
    rw [← F.toLinearEquiv.finrank_eq,finrank_prod,finrank_prod,hd]
    simp [E]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A'.toLinearMap) heq).mpr surj
  let J := (LinearEquiv.ofBijective A'.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  exact P4.transverse hU' hU hx J rfl

end Geo.Extend
