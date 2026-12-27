import RoundTwo.LossCount
import RoundTwo.LossLocal
import RoundTwo.Lines
import RoundTwo.Residual

/-! # Application of homogeneous rank and interpolation to the reduced polygon forms -/

noncomputable section
namespace RoundTwo.Loss
open MvPolynomial Jets Residual Finset
variable {n : ℕ} (P : CData n)

theorem noTriple : NoTriple P.L := Lines.noTriple P.a P.tri

theorem linear (i : Fin n) : (P.L i).IsHomogeneous 1 := Cyclic.homogeneous_L (P.a i)

theorem selection_spec (e : ℕ) : ∃ s : Selection (Fin n) ↥(selected P e), ∀ t, s.pair t = t.val := by
  refine selection_exists (fun t : ↥(selected P e) => t.val) Subtype.val_injective (fun t => ?_)
  exact (mem_powersetCard.mp (mem_filter.mp t.property).1).2

def selection (e : ℕ) := Classical.choose (selection_spec P e)

theorem pair (e : ℕ) (t : ↥(selected P e)) : (selection P e).pair t = t.val :=
  Classical.choose_spec (selection_spec P e) t

def charts (e : ℕ) : ∀ t, Chart (P.L ((selection P e).i t)) (P.L ((selection P e).j t)) :=
  Classical.choice (charts_exist (selection P e) (linear P) (noTriple P) (by simpa using P.hn))

abbrev maps (e : ℕ) := atCrossings (selection P e) (charts P e) (full P e)

theorem adj_side {e : ℕ} (t : ↥(selected P e))
    (ha : P.Adj ((selection P e).i t) ((selection P e).j t)) : t.val ∈ Pairs.sides P.σ := by
  rw [← pair P e t, Selection.pair]
  rcases ha with h|h
  · exact mem_image.mpr ⟨_,mem_univ ((selection P e).i t), by rw [h]⟩
  · exact mem_image.mpr ⟨_,mem_univ ((selection P e).j t), by rw [h, pair_comm]⟩

theorem parallel_mem {e : ℕ} (t : ↥(selected P e))
    (ha : P.Parallel ((selection P e).i t) ((selection P e).j t)) : t.val ∈ parallel P := by
  classical
  exact mem_filter.mpr ⟨(mem_filter.mp t.property).1, _, _, (selection P e).ne t,
    (pair P e t).symm, ha⟩

theorem vanishing {e : ℕ} {G : Form ℚ} {s : Fin 3} (he : P.F s = X 2 ^ e * G)
    (t : ↥(selected P e)) : maps P e t G = 0 := by
  have h := (selection P e).ne t
  change localMap (charts P e t) (full P e t) G = 0
  cases hJ : full P e t
  · change residue ((charts P e t).jet G) = 0
    rw [Chart.residue_jet]
    by_cases hp : P.Parallel ((selection P e).i t) ((selection P e).j t)
    · have ht := parallel_mem P t hp
      have ha := fun h' => side_finite P (adj_side P t h') ht
      have hle := ((mem_filter.mp t.property).2).resolve_right (not_not.mpr ht)
      have hn : e ≠ 0 := by
        intro hz
        have hs : t.val ∉ Pairs.sides P.σ := fun hh => side_finite P hh ht
        simp [full,useJet,hs,hz] at hJ
      rw [show e = 1 by omega] at he
      exact reduced_once P h ha (charts P e t) he
    · exact reduced_point P h hp (charts P e t) he
  · change (charts P e t).jet G = 0
    have ht := of_decide_eq_true hJ
    refine reduced_full P h (fun ha => ht.1 (adj_side P t ha)) (charts P e t) he ?_
    exact ht.2.imp_right (fun hp hh => hp (parallel_mem P t hh))

variable {e : ℕ} {G H : Form ℚ}

def Estimate (e : ℕ) (G H : Form ℚ) : Prop :=
  ∃ (g : ∀ t, maps P e t G = 0) (h : ∀ t, maps P e t H = 0),
    J P e + lost e * (parallel P).card = J₀ n ∧
    (P.m-e)^2 ≤ J P e + budget n ∧
    ∀ k : ℕ, 2*(P.m-e) ≤ k → 2*n-2 ≤ k →
      Module.finrank ℚ (Rank.Q G H (P.m-e) k) = (P.m-e)^2 ∧
      Function.Surjective (descended (maps P e) (P.m-e) k g h) ∧
      J P e + Module.finrank ℚ (LinearMap.ker (descended (maps P e) (P.m-e) k g h)) = (P.m-e)^2 ∧
      Module.finrank ℚ (LinearMap.ker (descended (maps P e) (P.m-e) k g h)) ≤ budget n

theorem estimate (r : Reduced P e G H) : Estimate P e G H := by
  have g := vanishing P r.left
  have h := vanishing P r.right
  have hb := target_bound P e r.le
  refine ⟨g,h,retained P e,hb,?_⟩
  intro k hk hi
  have hi' : 2 * Fintype.card (Fin n) - 2 ≤ k := by simpa only [Fintype.card_fin] using hi
  obtain ⟨hs,hr⟩ := crossing_rank (selection P e) (charts P e) (full P e) g h
    (linear P) (noTriple P) r.homG r.homH r.nzG r.nzH r.cop r.pos hk hi'
  refine ⟨Rank.finrank_Q r.homG r.homH r.nzG r.nzH r.cop r.pos hk,hs,hr,?_⟩
  rw [crossing_dimension (selection P e) (charts P e) (full P e) g h
    (linear P) (noTriple P) r.homG r.homH r.nzG r.nzH r.cop r.pos hk hi']
  exact Nat.sub_le_iff_le_add'.mpr hb

theorem relation (r : Reduced P e G H) {k : ℕ} (hk : 2*(P.m-e) ≤ k) (hi : 2*n-2 ≤ k)
    (hp : n*(budget n+2) ≤ k) :
    ∃ c : Fin (budget n+1) → ℚ, (∃ j, c j ≠ 0) ∧ ∃ y z : Rank.S ℚ (k-(P.m-e)),
      (∑ j, c j • cleared (X 2) P.D P.N n k j) = G * y.val + H * z.val := by
  obtain ⟨g,h,_,hb,_⟩ := estimate P r
  simpa only [Fintype.card_fin,CData.D,Cyclic.Dh,CData.L] using
    cleared_relation (B := budget n) (Z := X 2) (N := P.N)
      (selection P e) (charts P e) (full P e) g h
      (linear P) (noTriple P) r.homG r.homH r.nzG r.nzH r.cop r.pos hk
      (by simpa using hi) (by simpa using P.hn) (by simpa using hp)
      (isHomogeneous_X _ _) (Cyclic.homogeneous_Nh P.σ P.a P.apex)
      (Nat.sub_le_iff_le_add'.mpr hb)

end RoundTwo.Loss
