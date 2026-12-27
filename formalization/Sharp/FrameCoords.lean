import Sharp.FrameDual

/-! Recover the affine frame and triangular shear. The temporary parameter D
in encode permits us to recover prodX independently of all u coordinates. -/
noncomputable section
namespace Sharp.Frame
open RoundTwo.Gen
variable {m : ℕ} {R : Type} [Field R]

def undo (b a c p : V R) : V R :=
  (det (p-b) c / det a c, det a (p-b) / det a c)

theorem undo_act (b a c p : V R) (h : det a c ≠ 0) : undo b a c (act b a c p) = p := by
  apply Prod.ext
  · apply (div_eq_iff h).mpr
    simp only [act,det,Prod.fst_sub,Prod.snd_sub]
    ring
  · apply (div_eq_iff h).mpr
    simp only [act,det,Prod.fst_sub,Prod.snd_sub]
    ring

theorem act_undo (b a c p : V R) (h : det a c ≠ 0) : act b a c (undo b a c p) = p := by
  apply Prod.ext <;> simp only [act,undo] <;> field_simp <;>
    simp only [det,Prod.fst_sub,Prod.snd_sub] <;> ring

def origin (r : Tuple m R) := r (iO m)
def first (r : Tuple m R) := r (iX m) - origin r
def second (r : Tuple m R) := r (iC m) - origin r
def raw (r : Tuple m R) (j : Index m) := undo (origin r) (first r) (second r) (r j)

def encodePair (r : Tuple m R) (D : R) (j : Index m) : V R :=
  if j.val = 0 then origin r else if j.val = 1 then first r else if j.val = 2 then second r else
  ((raw r j).1, ((raw r j).2 - ((j.val-2 : ℕ) : R) - (m:R)*((raw r j).1-1))/D)

def encode (r : Tuple m R) (D : R) := flat (encodePair r D)
def decode (r : Tuple m R) := encode r (prodX (encode r 1))
def recover (q : Tuple m R) := decode (verticesOf q)

omit [Field R] in
theorem get_flat (r : Tuple m R) (i : Index m) : get (flat r) i = r i := by
  simp [get,flat]

theorem get_encode (r : Tuple m R) (D : R) (j : Index m) :
    get (encode r D) j = encodePair r D j := get_flat _ _

theorem decode_get (r : Tuple m R) :
    get (decode r) (iC m) = origin r ∧
    get (decode r) (iO m) = first r ∧ get (decode r) (iX m) = second r := by
  simp [decode,get_encode,encodePair,iC,iO,iX]

theorem origin_moved (s : Param m R) : origin (moved s) = get s (iC m) := by
  simp [origin,moved,act,point,xx,iO]

theorem first_moved (s : Param m R) : first (moved s) = get s (iO m) := by
  rw [first, origin_moved]
  ext <;> simp [moved,act,point,xx,uu,iX]

theorem second_moved (s : Param m R) : second (moved s) = get s (iX m) := by
  rw [second, origin_moved]
  ext <;> simp [moved,act,point,xx,iC]

theorem raw_moved {s : Param m R} (h : det (get s (iO m)) (get s (iX m)) ≠ 0)
    (j : Index m) : raw (moved s) j = point s j := by
  rw [raw,origin_moved,first_moved,second_moved]
  exact undo_act _ _ _ _ h

theorem prodX_congr {s t : Param m R}
    (h : ∀ j : Index m, 2 < j.val → s (j,false) = t (j,false)) :
    prodX s = prodX t := by
  have eq : xx s = xx t := by
    funext j
    by_cases h2 : 2 < j.val
    · simp only [xx,h j h2]
    · by_cases hk : j.val < 2
      · simp [xx,hk]
      · have hv : j.val = 2 := by omega
        simp [xx,hv]
  simp only [prodX,dx,eq]

theorem prod_encode (r : Tuple m R) (D : R) : prodX (encode r D) = prodX (encode r 1) := by
  apply prodX_congr
  intro j hj
  simp [encode,flat,encodePair,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega,show j.val ≠ 2 by omega]

theorem prod_moved {s : Param m R} (h : det (get s (iO m)) (get s (iX m)) ≠ 0) :
    prodX (encode (moved s) 1) = prodX s := by
  apply prodX_congr
  intro j hj
  simp [encode,flat,encodePair,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega,show j.val ≠ 2 by omega,
    raw_moved h,point,xx,show ¬ j.val < 2 by omega]

theorem decode_moved {s : Param m R} (h : Regular s) : decode (moved s) = s := by
  rw [decode,prod_moved h.2.1]
  suffices hh : ∀ j, encodePair (moved s) (prodX s) j = get s j by
    rw [encode,funext hh]
    funext i
    rcases i with ⟨j,b⟩
    cases b <;> rfl
  intro j
  by_cases h0 : j.val = 0
  · have ej : j = iC m := Fin.ext h0
    simp [encodePair,origin_moved,ej,iC]
  by_cases h1 : j.val = 1
  · have ej : j = iO m := Fin.ext h1
    simp [encodePair,first_moved,ej,iO]
  by_cases h2 : j.val = 2
  · have ej : j = iX m := Fin.ext h2
    simp [encodePair,second_moved,ej,iX]
  simp only [encodePair,h0,h1,h2,ite_false,raw_moved h.2.1,point,xx,uu,
    show ¬ j.val < 2 by omega,show ¬ j.val ≤ 2 by omega,get]
  apply Prod.ext
  · rfl
  · apply (div_eq_iff h.1).mpr
    ring

theorem moved_decode {r : Tuple m R}
    (ha : det (first r) (second r) ≠ 0) (hd : prodX (encode r 1) ≠ 0) :
    moved (decode r) = r := by
  obtain ⟨e0,e1,e2⟩ := decode_get r
  funext j
  by_cases h0 : j.val = 0
  · have ej : j = iC m := Fin.ext h0
    rw [ej]
    have he := second_moved (decode r)
    rw [e2,second,origin_moved,e0,second] at he
    simpa only [sub_left_inj] using he
  by_cases h1 : j.val = 1
  · have ej : j = iO m := Fin.ext h1
    rw [ej]
    exact (origin_moved (decode r)).trans e0
  by_cases h2 : j.val = 2
  · have ej : j = iX m := Fin.ext h2
    rw [ej]
    have he := first_moved (decode r)
    rw [e1,first,origin_moved,e0,first] at he
    simpa only [sub_left_inj] using he
  have he : point (decode r) j = raw r j := by
    have hx : xx (decode r) j = (raw r j).1 := by
      simp [xx,decode,encode,flat,encodePair,h0,h1,h2,show ¬ j.val < 2 by omega]
    rw [point,hx]
    apply Prod.ext
    · rfl
    · simp only [h0,h1,ite_false,uu,show ¬ j.val ≤ 2 by omega,decode,prod_encode]
      simp only [encode,flat,encodePair,h0,h1,h2,ite_false,ite_true]
      rw [mul_div_cancel₀ _ (show prodX (flat (encodePair r 1)) ≠ 0 from hd)]
      ring
  rw [moved,e0,e1,e2,he]
  exact act_undo _ _ _ _ ha

end Sharp.Frame
