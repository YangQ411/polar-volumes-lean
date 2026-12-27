import RoundTwo.JetsCharts

/-!
# Independent interpolation at projective crossings

Pairs may be omitted, and a selected pair may have a scalar or full
target. We interpolate in all full targets and project componentwise.
-/

noncomputable section
namespace RoundTwo.Jets
open MvPolynomial

variable {K : Type*} [Field K] {I P : Type*}

/-- The projective condition is imposed also on points at infinity. -/
def NoTriple (L : I → Form K) : Prop :=
  ∀ i j r, i ≠ j → r ≠ i → r ≠ j → ∀ x : Fin 3 → K,
    eval x (L i) = 0 → eval x (L j) = 0 → eval x (L r) = 0 → x = 0

/-- Select each desired unordered pair once. No orientation convention is required. -/
structure Selection (I P : Type*) [DecidableEq I] where
  i : P → I
  j : P → I
  ne : ∀ p, i p ≠ j p
  inj : Function.Injective fun p => ({i p, j p} : Finset I)

variable [DecidableEq I] (s : Selection I P)

def Selection.pair (p : P) : Finset I := {s.i p, s.j p}

@[simp] theorem Selection.card_pair (p : P) : (s.pair p).card = 2 := by
  simp [Selection.pair, s.ne p]

theorem Selection.separate {p q : P} (hpq : q ≠ p) :
    ∃ r ∈ s.pair q, r ∉ s.pair p := by
  apply Finset.not_subset.mp
  intro h
  exact hpq (s.inj (Finset.eq_of_subset_of_card_le h (by simp [s.ne p, s.ne q])))


/-- Conversion from arbitrary distinct unordered two-element sets. -/
theorem selection_exists (a : P → Finset I) (ha : Function.Injective a)
    (hc : ∀ p, (a p).card = 2) : ∃ s : Selection I P, ∀ p, s.pair p = a p := by
  choose i j hne he using fun p => Finset.card_eq_two.mp (hc p)
  have hi : Function.Injective fun p => ({i p, j p} : Finset I) := by
    intro p q h
    apply ha
    rw [he p, he q]
    exact h
  exact ⟨⟨i, j, hne, hi⟩, fun p => (he p).symm⟩

variable [Fintype I] {L : I → Form K}

/-- For three or more lines we can use any other line as third coordinate. -/
theorem charts_exist (hL : ∀ i, (L i).IsHomogeneous 1) (hn : NoTriple L)
    (hc : 3 ≤ Fintype.card I) :
    Nonempty (∀ p, Chart (L (s.i p)) (L (s.j p))) := by
  have h : ∀ p, Nonempty (Chart (L (s.i p)) (L (s.j p))) := by
    intro p
    have hs : ¬ Finset.univ ⊆ s.pair p := by
      intro h
      have hcard := Finset.card_le_card h
      rw [Finset.card_univ, s.card_pair] at hcard
      omega
    obtain ⟨r, _, hr⟩ := Finset.not_subset.mp hs
    simp [Selection.pair] at hr
    obtain ⟨c, _⟩ := chart_exists (L r) (hL _) (hL _) (hL r)
      (hn _ _ r (s.ne p) hr.1 hr.2)
    exact ⟨c⟩
  exact ⟨fun p => Classical.choice (h p)⟩

def separator (L : I → Form K) (p : P) : Form K :=
  ∏ r ∈ Finset.univ \ s.pair p, L r ^ 2

theorem separator_degree (hL : ∀ i, (L i).IsHomogeneous 1) (p : P) :
    (separator s L p).IsHomogeneous (2 * (Fintype.card I - 2)) := by
  have h := IsHomogeneous.prod (Finset.univ \ s.pair p) (fun r => L r ^ 2) (fun _ => 2)
    (fun r _ => (hL r).pow 2)
  simpa [separator, Finset.card_sdiff_of_subset (Finset.subset_univ _), Nat.mul_comm] using h

variable (charts : ∀ p, Chart (L (s.i p)) (L (s.j p)))

theorem separator_unit (hn : NoTriple L) (p : P) :
    IsUnit ((charts p).jet (separator s L p)) := by
  rw [unit_iff, Chart.residue_jet, separator, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  have hr' := (Finset.mem_sdiff.mp hr).2
  simp [Selection.pair] at hr'
  rw [map_pow]
  apply pow_ne_zero
  intro hz
  exact (charts p).point_ne (hn _ _ r (s.ne p) hr'.1 hr'.2 _
    (charts p).point_left (charts p).point_right hz)

theorem separator_zero {p q : P} (hpq : q ≠ p) :
    (charts q).jet (separator s L p) = 0 := by
  obtain ⟨r, hr, hr'⟩ := s.separate hpq
  rw [separator, map_prod]
  refine Finset.prod_eq_zero (f := fun x => (charts q).jet (L x ^ 2))
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr'⟩) ?_
  simp only [Selection.pair, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · rw [map_pow, Chart.jet_left, u_sq]
  · rw [map_pow, Chart.jet_right, v_sq]

theorem denominator_sq (full : P → Bool) (p : P) :
    localMap (charts p) (full p) ((∏ r, L r) ^ 2) = 0 := by
  rw [localMap, AlgHom.comp_apply, ← Finset.prod_pow, map_prod]
  have h : (charts p).jet (L (s.i p) ^ 2) = 0 := by rw [map_pow, Chart.jet_left, u_sq]
  rw [Finset.prod_eq_zero (f := fun x => (charts p).jet (L x ^ 2)) (Finset.mem_univ _) h, map_zero]

section Pad

variable {F G : Form K} (c : Chart F G)

/-- The four monomials of degree r+2, before multiplying by the separator. -/
def pad (r : ℕ) (x : Jet K) : Form K :=
  x.fst.fst • (c.T ^ (r + 2)) +
  x.fst.snd • (F * c.T ^ (r + 1)) +
  x.snd.fst • (G * c.T ^ (r + 1)) +
  x.snd.snd • (F * G * c.T ^ r)

theorem pad_degree (hF : F.IsHomogeneous 1) (hG : G.IsHomogeneous 1) (r : ℕ) (x : Jet K) :
    (pad c r x).IsHomogeneous (r + 2) := by
  have h₀ : (c.T ^ (r+2)).IsHomogeneous (r+2) := by simpa using c.hT.pow (r+2)
  have h₁ : (F * c.T ^ (r+1)).IsHomogeneous (r+2) := by
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hF.mul (c.hT.pow (r+1))
  have h₂ : (G * c.T ^ (r+1)).IsHomogeneous (r+2) := by
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hG.mul (c.hT.pow (r+1))
  have h₃ : (F * G * c.T ^ r).IsHomogeneous (r+2) := by
    simpa [Nat.add_comm] using (hF.mul hG).mul (c.hT.pow r)
  simp only [pad, MvPolynomial.smul_eq_C_mul]
  exact (((h₀.C_mul _).add (h₁.C_mul _)).add (h₂.C_mul _)).add (h₃.C_mul _)

theorem jet_pad (r : ℕ) (x : Jet K) : c.jet (pad c r x) = x := by
  simp only [pad, map_add, map_smul, map_mul, map_pow, c.jet_left, c.jet_right, c.jet_third,
    one_pow, mul_one, expansion]

end Pad

/-- Interpolate a single prescribed jet, with zero jets at all other pairs. -/
theorem isolate (hL : ∀ i, (L i).IsHomogeneous 1) (hn : NoTriple L)
    {k : ℕ} (hk : 2 * Fintype.card I - 2 ≤ k) (p : P) (x : Jet K) :
    ∃ f : homogeneousSubmodule (Fin 3) K k,
      (charts p).jet f.val = x ∧ ∀ q, q ≠ p → (charts q).jet f.val = 0 := by
  have hc : 2 ≤ Fintype.card I := by
    simpa using Finset.card_le_card (Finset.subset_univ (s.pair p))
  let r := k - (2 * Fintype.card I - 2)
  have hd : 2 * (Fintype.card I - 2) + (r + 2) = k := by unfold r; omega
  obtain ⟨a, ha⟩ := separator_unit s charts hn p
  let y : Jet K := ↑(a⁻¹) * x
  have hf := (separator_degree s hL p).mul (pad_degree (charts p) (hL _) (hL _) r y)
  rw [hd] at hf
  refine ⟨⟨_, hf⟩, ?_, ?_⟩
  · change (charts p).jet (separator s L p * pad (charts p) r y) = x
    rw [map_mul, jet_pad, ← ha]
    simp [y]
  · intro q hq
    change (charts q).jet (separator s L p * pad (charts p) r y) = 0
    rw [map_mul, separator_zero s charts hq, zero_mul]

variable [Fintype P]

theorem simultaneous (full : P → Bool)
    (hL : ∀ i, (L i).IsHomogeneous 1) (hn : NoTriple L)
    {k : ℕ} (hk : 2 * Fintype.card I - 2 ≤ k) :
    Function.Surjective (LinearMap.pi fun p =>
      (localMap (charts p) (full p)).toLinearMap.domRestrict (homogeneousSubmodule (Fin 3) K k)) := by
  classical
  intro z
  choose x hx using fun p => project_surjective (K := K) (full p) (z p)
  choose f hf hz using fun p => isolate s charts hL hn hk p (x p)
  refine ⟨∑ p, f p, ?_⟩
  funext q
  change project (full q) ((charts q).jet (↑(∑ p, f p) : Form K)) = z q
  rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single q]
  · rw [hf, hx]
  · intro p _ hpq
    exact hz p q hpq.symm
  · simp

/-- Existence of charts in the polygon range, interpolation for every
choice of charts and reversal compatibility at fixed third coordinate. -/
theorem R8c_INTERP (full : P → Bool)
    (hL : ∀ i, (L i).IsHomogeneous 1) (hn : NoTriple L)
    {k : ℕ} (hk : 2 * Fintype.card I - 2 ≤ k) :
    (3 ≤ Fintype.card I → Nonempty (∀ p, Chart (L (s.i p)) (L (s.j p)))) ∧
    (∀ cs : ∀ p, Chart (L (s.i p)) (L (s.j p)),
      Function.Surjective (LinearMap.pi fun p =>
        (localMap (cs p) (full p)).toLinearMap.domRestrict (homogeneousSubmodule (Fin 3) K k))) ∧
    (∀ p, ∀ c : Chart (L (s.i p)) (L (s.j p)), ∀ d : Chart (L (s.j p)) (L (s.i p)),
      c.T = d.T → ∀ f, d.jet f = flipUV (c.jet f)) :=
  ⟨charts_exist s hL hn, fun cs => simultaneous s cs full hL hn hk, fun _ => jet_reverse⟩

end RoundTwo.Jets
