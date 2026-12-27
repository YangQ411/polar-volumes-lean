import Sharp.FrameMap

/-! Rational evaluation via pairs of polynomials with a denominating polynomial
that is nonzero at the chosen tuple. No specialization on the fraction field. -/
noncomputable section
namespace Sharp.Trans
open RoundTwo.Gen PolarVolumes.Incidence
open MvPolynomial
variable {m : ℕ}

abbrev inc (m : ℕ) : Params m →+* K m := algebraMap (Params m) (K m)

def exclusion {R : Type} [CommRing R] (s : Param m R) : R :=
  prodX s * det (get s (iO m)) (get s (iX m)) *
    (∏ i, height s i) * ∏ i, turn (moved s) i (σ m i) (σ m (σ m i))

theorem map_exclude {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (s : Param m R) :
    f (exclusion s) = exclusion (f ∘ s) := by
  simp only [exclusion,map_mul,map_prod,Frame.map_prodX,Frame.map_det,
    Frame.map_get,Frame.map_height,Frame.map_turn]

theorem exclude_iff {R : Type} [CommRing R] [IsDomain R] (s : Param m R) :
    exclusion s ≠ 0 ↔ Regular s := by
  simp only [exclusion,Regular, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_true_left, and_assoc]

def guard (m : ℕ) : Params m := exclusion (m := m) X

theorem guard_ne (h : Regular (generic m)) : guard m ≠ 0 := by
  intro he
  have h' : inc m (guard m) ≠ 0 := by
    rw [guard,map_exclude,exclude_iff]
    exact h
  exact h' (by rw [he,map_zero])

theorem eval_param (s : Param m ℚ) : (eval s) ∘ (X : Label m → Params m) = s := by
  ext
  simp

theorem eval_guard (s : Param m ℚ) : eval s (guard m) ≠ 0 ↔ Regular s := by
  rw [guard,map_exclude,eval_param,exclude_iff]

def At (s : Param m ℚ) (x : K m) (r : ℚ) : Prop :=
  ∃ n d : Params m, eval s d ≠ 0 ∧ inc m n = inc m d * x ∧ eval s n = eval s d * r

variable {s : Param m ℚ} {x y : K m} {r t : ℚ}

theorem At.add (hx : At s x r) (hy : At s y t) : At s (x+y) (r+t) := by
  obtain ⟨n,d,hd,hn,en⟩ := hx
  obtain ⟨a,b,hb,ha,ea⟩ := hy
  refine ⟨n*b+d*a,d*b, by rw [map_mul]; exact mul_ne_zero hd hb, ?_, ?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,hn,ha]
    ring
  · rw [map_add,map_mul,map_mul,map_mul,en,ea]
    ring

theorem At.mul (hx : At s x r) (hy : At s y t) : At s (x*y) (r*t) := by
  obtain ⟨n,d,hd,hn,en⟩ := hx
  obtain ⟨a,b,hb,ha,ea⟩ := hy
  refine ⟨n*a,d*b, by rw [map_mul]; exact mul_ne_zero hd hb, ?_, ?_⟩
  · rw [map_mul,map_mul,hn,ha]
    ring
  · rw [map_mul,map_mul,en,ea]
    ring

/-- Any cleared identity can be evaluated, even if this particular multiplier
vanishes. Cancellation takes place only for the denominator in At. -/
theorem At.clear (hx : At s x r) (a b : Params m)
    (he : inc m a = inc m b * x) : eval s a = eval s b * r := by
  obtain ⟨n,d,hd,hn,en⟩ := hx
  have eq : d*a = b*n := by
    apply IsFractionRing.injective (Params m) (K m)
    change inc m (d*a) = inc m (b*n)
    rw [map_mul,map_mul,hn,he]
    ring
  have hs := congrArg (eval s) eq
  rw [map_mul,map_mul,en] at hs
  apply mul_left_cancel₀ hd
  rw [hs]
  ring

theorem at_row (h : Regular (generic m)) (hs : Regular s) (i : Label m) :
    At s (flat (row (generic m)) i) (flat (row s) i) := by
  let z : Param m (Params m) := X
  let num : Index m → V (Params m) := fun j =>
    (((moved z (σ m j)).2 - (moved z j).2), ((moved z j).1 - (moved z (σ m j)).1))
  have aux {R : Type} [Field R] (f : Params m →+* R) (hh : Regular (f ∘ z)) :
      f (flat num i) = f (height z i.1) * flat (row (f ∘ z)) i := by
    have e1 (j : Index m) : f (moved z j).1 = (moved (f ∘ z) j).1 :=
      congrArg Prod.fst (Frame.map_moved f z j)
    have e2 (j : Index m) : f (moved z j).2 = (moved (f ∘ z) j).2 :=
      congrArg Prod.snd (Frame.map_moved f z j)
    have ne := hh.2.2.1 i.1
    simp only [flat, num, row, apply_ite f, map_sub, e1, e2, Frame.map_height]
    split <;> field_simp
  have es : (eval s) ∘ z = s := eval_param s
  refine ⟨flat num i,height z i.1,?_,aux (inc m) h,?_⟩
  · rw [Frame.map_height,es]
    exact hs.2.2.1 _
  · have k := aux (eval s) (es.symm ▸ hs)
    rwa [es] at k

theorem at_poly (e : K m ≃+* K m)
    (he : ∀ i, e (generic m i) = flat (row (generic m)) i)
    (h : Regular (generic m)) (hs : Regular s) (p : Params m) :
    At s (e (inc m p)) (eval (flat (row s)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : e (inc m (C c)) = inc m (C c) :=
      DFunLike.congr_fun (Subsingleton.elim
        ((e : K m →+* K m).comp ((inc m).comp C)) ((inc m).comp C)) c
    exact ⟨C c,1,by simp,by rw [hc,map_one,one_mul],by simp⟩
  | add p q hp hq =>
    rw [map_add,map_add,map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,eval_X]
    apply hp.mul
    change At s (e (generic m i)) _
    rw [he]
    exact at_row h hs i

theorem eval_tuple (q : Index m → V ℚ) :
    (tupleEval ℚ q).toRingHom = eval (flat q) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [tupleEval]
  · rintro ⟨i,b⟩
    cases b <;> simp [tupleEval,flat]

end Sharp.Trans
