import RoundTwoPlus.Denominator
import Pilot.Cone

noncomputable section
namespace RoundTwoPlus
open RoundTwo RoundTwo.Gen PolarVolumes.Incidence Filter Topology

/-- Original integer labels in their rational row order. -/
def intRows (k : ℕ) (t : Index k × Bool → ℤ) : Index k → ℚ × ℚ :=
  fun i => (t (i,false),t (i,true))

theorem rationalRows {k : ℕ} (V : Set (Index k → ℝ × ℝ)) (hV : IsOpen V)
    (h : V.Nonempty) : ∃ q, rowCast k q ∈ V := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp hV x hx
  choose f hf using fun i => exists_rat_btwn (show (x i).1 - ε < (x i).1 + ε by linarith)
  choose g hg using fun i => exists_rat_btwn (show (x i).2 - ε < (x i).2 + ε by linarith)
  refine ⟨fun i => (f i, g i),hb ?_⟩
  rw [Metric.mem_ball,dist_pi_lt_iff he]
  intro i
  rw [Prod.dist_eq, max_lt_iff]
  change dist (f i : ℝ) (x i).1 < ε ∧ dist (g i : ℝ) (x i).2 < ε
  rw [Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
  constructor <;> constructor <;> linarith [(hf i).1,(hf i).2,(hg i).1,(hg i).2]

/-- Every prescribed residue class, after positive rational normalization, meets
each nonempty relatively open subset. Both tuples are in the strict chamber. -/
theorem approximate (k a : ℕ) (ha : 1 ≤ a) (b : Index k × Bool → ℤ)
    (U : Set ↥(strictRows (σ k))) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ t : Index k × Bool → ℤ, (∀ j, t j ≡ b j [ZMOD a]) ∧
      intRows k t ∈ admissibleRows k ∧ ∃ r : ℚ, 0 < r ∧
      rowCast k (divideRows k (intRows k t) r) ∈ Subtype.val '' U := by
  obtain ⟨q,hq⟩ := rationalRows (k := k) (Subtype.val '' U)
    ((strict_open _).isOpenMap_subtype_val _ ho) (hu.image _)
  let f : Index k × Bool → ℚ := fun j => if j.2 then (q j.1).2 else (q j.1).1
  obtain ⟨L,hL,c,hc⟩ := commonDenominator f
  let B := rowCast k (intRows k b)
  let A : ℝ := (a : ℝ) * L
  have ha' : 0 < (a : ℝ) := by exact_mod_cast Nat.lt_of_succ_le ha
  have hA : 0 < A := mul_pos ha' (by exact_mod_cast hL)
  have lim : Tendsto (fun m : ℕ => rowCast k q + (m : ℝ)⁻¹ • (A⁻¹ • B))
      atTop (𝓝 (rowCast k q)) := by
    simpa using (tendsto_const_nhds (x := rowCast k q)).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const (A⁻¹ • B))
  obtain ⟨m,hm,mem⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (lim.eventually (((strict_open _).isOpenMap_subtype_val _ ho).eventually_mem hq))).exists
  let t := fun i => b i + (a : ℤ) * (m * c i)
  let r : ℚ := a * L * m
  have hr : 0 < r := by unfold r; positivity
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have norm : rowCast k (intRows k t) =
      (r : ℝ) • (rowCast k q + (m : ℝ)⁻¹ • (A⁻¹ • B)) := by
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have hrA : (r : ℝ) = A * m := by simp [r,A]
    rw [hrA,smul_add,← smul_assoc,smul_eq_mul,mul_inv_cancel_right₀ hm',
      smul_inv_smul₀ hA.ne']
    ext i <;> simp [intRows,rowCast,B,t,A,hc,f] <;> ring
  have hs : rowCast k q + (m : ℝ)⁻¹ • (A⁻¹ • B) ∈ strictRows (σ k) := by
    obtain ⟨x,_,e⟩ := mem
    rw [← e]
    exact x.property
  refine ⟨t,fun i => Int.ModEq.symm (Int.modEq_iff_add_fac.mpr ⟨(m : ℤ)*c i,rfl⟩),
    show rowCast k (intRows k t) ∈ strictRows (σ k) from norm.symm ▸ Pilot.strict_smul hs hr',r,hr,?_⟩
  have ev : rowCast k (divideRows k (intRows k t) r) =
      (r : ℝ)⁻¹ • rowCast k (intRows k t) := by
    ext i <;> simp [rowCast,divideRows,div_eq_mul_inv,mul_comm]
  rwa [ev,norm,inv_smul_smul₀ hr'.ne']

end RoundTwoPlus
