import Results.AnalyticChartBalance

noncomputable section
namespace PolarVolumes.Analytic
open Toric Moment Reduction
open PentagonToric (Vec det)
open scoped ContDiff Topology Classical
variable {ι : Type} [Fintype ι] {v : ι → Vec}

structure BasisData (v : ι → Vec) where
  r : ι
  s : ι
  t : ι
  hd : det (v r) (v s) (v t) = 1
  off : ∀ i j : ι, ∃ k, k ≠ i ∧ k ≠ j
  dim : Module.finrank ℝ (rowSpace v) = 3

namespace Patch
variable (P : Analytic.Patch v) (B : BasisData v)

def raw (z : W) : ι → ℂ := fun k =>
  factor P.i (z 0) k * factor P.j (z 1) k *
    (factor B.r (z 2 ^ ev P.c (cross (v B.s) (v B.t))) k *
      factor B.s (z 2 ^ ev P.c (cross (v B.t) (v B.r))) k *
      factor B.t (z 2 ^ ev P.c (cross (v B.r) (v B.s))) k)

theorem raw_ne (z : W) (hz : z ∈ cylinder) (k : ι) (hi : k ≠ P.i) (hj : k ≠ P.j) :
    P.raw B z k ≠ 0 := by
  have h (i : ι) (m : ℤ) : factor i (z 2 ^ m) k ≠ 0 := by
    unfold factor
    split
    · exact zpow_ne_zero _ hz
    · exact one_ne_zero
  exact mul_ne_zero (mul_ne_zero (by simp [factor,hi]) (by simp [factor,hj]))
    (mul_ne_zero (mul_ne_zero (h _ _) (h _ _)) (h _ _))

theorem raw_smooth (z : W) (hz : z ∈ cylinder) :
    ContDiffAt ℝ ∞ (P.raw B) z := by
  have he (i : Fin 3) : AnalyticAt ℂ (fun y : W => y i) z :=
    (show W →L[ℂ] ℂ from ContinuousLinearMap.proj i).analyticAt z
  have hc (k i : ι) (g : W → ℂ) (h : AnalyticAt ℂ g z) :
      AnalyticAt ℂ (fun y => factor i (g y) k) z := by
    by_cases eq : k = i
    · simpa [factor,eq] using h
    simp only [factor,eq,ite_false]
    exact analyticAt_const
  apply contDiffAt_pi.mpr
  intro k
  have ha : AnalyticAt ℂ (fun y => P.raw B y k) z :=
    ((hc k _ _ (he 0)).mul (hc k _ _ (he 1))).mul
      (((hc k _ _ ((he 2).zpow hz)).mul (hc k _ _ ((he 2).zpow hz))).mul
        (hc k _ _ ((he 2).zpow hz)))
  exact ha.contDiffAt.restrict_scalars ℝ

theorem raw_mono (z : W) (hz : z ∈ cylinder) :
    mono v (P.raw B z) = P.monomial z := by
  funext a
  have e : ev P.c a.val =
      ev (v B.r) a.val * ev P.c (cross (v B.s) (v B.t)) +
      ev (v B.s) a.val * ev P.c (cross (v B.t) (v B.r)) +
      ev (v B.t) a.val * ev P.c (cross (v B.r) (v B.s)) := by
    conv_lhs => rw [← reconstruct _ _ _ B.hd a.val]
    simp only [expand,ev_add,ev_z]
  simp only [mono,raw,mul_pow,Finset.prod_mul_distrib]
  rw [prod_factor,prod_factor,prod_factor,prod_factor,prod_factor]
  change _ = z 0 ^ (ev (v P.i) a.val).toNat * z 1 ^ (ev (v P.j) a.val).toNat *
    z 2 ^ ev P.c a.val
  rw [e,zpow_add₀ hz,zpow_add₀ hz]
  have h (i : ι) (m : ℤ) : (z 2 ^ m) ^ (ev (v i) a.val).toNat =
      z 2 ^ (ev (v i) a.val * m) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (a.property i),← zpow_mul,mul_comm]
  simp only [h]

theorem scale_map (x : ι → ℂ) (D : (ι → ℂ) → Balance.K v)
    (hD : ContDiffAt ℝ ∞ D x) :
    ContDiffAt ℝ ∞ (fun y => Reduction.Patch.Balance.scaled y (D y).val) x := by
  apply contDiffAt_pi.mpr
  intro k
  have h : ContDiffAt ℝ ∞ (fun y => Real.exp ((D y).val k)) x :=
    (((ContinuousLinearMap.proj k : (ι → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp x
      ((Balance.K v).subtypeL.contDiff.contDiffAt.comp x hD))).exp
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x h).mul
    (show ContDiffAt ℝ ∞ (fun y : ι → ℂ => y k) x by fun_prop)

theorem scale_mono (x : ι → ℂ) (d : Balance.K v) :
    mono v (Reduction.Patch.Balance.scaled x d.val) = mono v x := by
  refine mono_exp v x d.val ?_
  intro l
  have hk : d.val ∈ Reduction.Patch.Balance.kernel v := d.property
  exact hk _ (Submodule.subset_span (Set.mem_range_self l))

theorem scale_ne (x : ι → ℂ) (d : Balance.K v) (hn : x ≠ 0) :
    Reduction.Patch.Balance.scaled x d.val ≠ 0 := by
  intro eq
  apply hn
  funext k
  have ht : (Real.exp (d.val k) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  exact (mul_eq_zero.mp (congrFun eq k)).resolve_left ht


theorem c_positive (k : ι) (hi : k ≠ P.i) (hj : k ≠ P.j) :
    (0:ℝ) < det (v k) (v P.i) (v P.j) := by
  rw [cyclic_det]
  exact_mod_cast P.hp k hi hj

def realPatch : Reduction.Patch v where
  i := P.i
  j := P.j
  w := P.c
  ne := by
    intro e
    have hd := P.hd
    rw [e,show det (v P.j) (v P.j) P.c = 0 by unfold det; ring] at hd
    contradiction
  basis := P.hd
  pos := by
    obtain ⟨k,hi,hj⟩ := B.off P.i P.j
    apply Finset.sum_pos'
    · intro l _
      by_cases hl : l = P.i
      · rw [hl,show det (v P.i) (v P.i) (v P.j) = 0 by unfold det;ring]
        simp
      by_cases hm : l = P.j
      · rw [hm,show det (v P.j) (v P.i) (v P.j) = 0 by unfold det;ring]
        simp
      exact (P.c_positive l hl hm).le
    · exact ⟨k,Finset.mem_univ _,P.c_positive k hi hj⟩
  dim := B.dim


theorem representative (p : Reduction.Patch v)
    (hc : ∀ k, k ≠ p.i → k ≠ p.j → 0 < p.C k)
    (x : ι → ℂ) (hx : x ≠ 0) (hn : ∀ k, k ≠ p.i → k ≠ p.j → x k ≠ 0) :
    ∃ S : (ι → ℂ) → ι → ℂ, ContDiffAt ℝ ∞ S x ∧ ∀ᶠ y in 𝓝 x,
      S y ∈ coneShell v ∧ mono v (S y) = mono v y := by
  obtain ⟨D,hD,h⟩ := Balance.local_balance p hc x hn
  let S := fun y => Reduction.Patch.Balance.scaled y (D y).val
  refine ⟨S,scale_map x D hD,?_⟩
  filter_upwards [h,continuousAt_id.eventually_ne hx] with y hy hne
  exact ⟨⟨hy,scale_ne y (D y) hne⟩,scale_mono y (D y)⟩

include B in
theorem local_lift (z : W) (hz : z ∈ cylinder) :
    ∃ L : W → ι → ℂ, ContDiffAt ℝ ∞ L z ∧ ∀ᶠ y in 𝓝 z,
      L y ∈ coneShell v ∧ mono v (L y) = (P.write y).val := by
  have hne : P.raw B z ≠ 0 := by
    obtain ⟨k,hi,hj⟩ := B.off P.i P.j
    exact fun e => P.raw_ne B z hz k hi hj (congrFun e k)
  obtain ⟨S,hS,h⟩ := representative (P.realPatch B) P.c_positive (P.raw B z) hne (P.raw_ne B z hz)
  have hs := P.raw_smooth B z hz
  refine ⟨S ∘ P.raw B,hS.comp z hs,?_⟩
  filter_upwards [hs.continuousAt.eventually h,open_cylinder.eventually_mem hz] with y hy hcy
  exact ⟨hy.1,hy.2.trans ((P.raw_mono B y hcy).trans (P.write_val y hcy).symm)⟩

end Patch


open PentagonToric in
def pentagonData : BasisData ray :=
  ⟨0,1,2,full_basis_det,by decide,Reduction.Pentagon.row_dims⟩

open HexagonToric in
def hexagonData : BasisData ray :=
  ⟨0,1,2,full_basis_det,by decide,Reduction.Hexagon.row_dims⟩

end PolarVolumes.Analytic
