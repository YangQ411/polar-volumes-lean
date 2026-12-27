import Fwd.Cover

noncomputable section
namespace Fwd.Cover
open Sharp RoundTwo.Gen PolarVolumes PolarVolumes.Analytic
open Set
open P2Q (Cstar)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 30000
set_option synthInstance.maxHeartbeats 400000
variable {m : ℕ} {s : Param m ℤ}

def cut {Z : Type} [TopologicalSpace Z] (S T : Set Z) :
    ↥(S ∩ T) ≃ₜ {x : S // x.val ∈ T} where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def pred (i : Index m) (_ : 0 < i.val) : Index m := ⟨i.val-1, by omega⟩

theorem prev (i : Index m) (h : 0 < i.val) : σ m (pred i h) = i := by
  apply Fin.ext
  rw [nextVal _ (by simp only [pred]; omega)]
  simp only [pred]
  omega

theorem enters (hs : Strict (point s)) (i : Index m) (h : 0 < i.val)
    (x : src hs i) (hn : σ m i ∉ Analytic.face x.val) :
    x.val ∈ src hs (pred i h) := by
  apply (srcFace _ _ _).mpr
  intro k hk
  have H : k = i ∨ k = σ m i := (srcFace _ _ _).mp x.property hk
  rw [prev]
  exact Or.inr (H.resolve_right fun e => hn (e ▸ hk))

theorem earlier (hs : Strict (point s)) (i : Index m) (h : 0 < i.val) :
    src hs (pred i h) ⊆ part hs i.val :=
  fun _ hx => ⟨pred i h,by simp only [pred];omega,hx⟩

theorem midMeet (hs : Strict (point s)) (i : Index m) (h : 0 < i.val)
    (k : i.val < m+2) (x : src hs i) :
    x.val ∈ part hs i.val ↔ (coord hs i x).2.1 ≠ 0 := by
  have hj : σ m i ∈ Analytic.face x.val ↔ (coord hs i x).2.1 = 0 :=
    (patch hs i).face_j _ x.property
  rw [Ne,←hj]
  constructor
  · rintro ⟨l,hl,hx⟩ hn
    have e : σ m i = l ∨ σ m i = σ m l := (srcFace _ _ _).mp hx hn
    have h₁ := nextVal i k
    have h₂ := nextVal l (by omega)
    simp only [Fin.ext_iff] at e
    omega
  · exact fun hn => earlier hs i h (enters hs i h x hn)

theorem factor (hs : Strict (point s)) (i : Index m) (h : 0 < i.val) (k : i.val < m+2) :
    src hs i ∩ part hs i.val ⊆ src hs (pred i h) := by
  rintro x ⟨hx,ht⟩
  exact enters hs i h ⟨x,hx⟩ fun hn =>
    (midMeet hs i h k ⟨x,hx⟩).mp ht (((patch hs i).face_j _ hx).mp hn)

def middle (hs : Strict (point s)) (i : Index m) (h : 0 < i.val) (k : i.val < m+2) :
    ↥(src hs i ∩ part hs i.val) ≃ₜ ℂ × Cstar × Cstar :=
  ((cut _ _).trans ((coord hs i).subtype (q := fun p => p.2.1 ≠ 0)
    (midMeet hs i h k))).trans P2Q.midModel

def last (m : ℕ) : Index m := ⟨m+2,by omega⟩

theorem lastNext (m : ℕ) : σ m (last m) = iC m := by
  apply Fin.ext
  change (finRotate (m+3) (last m)).val = _
  rw [coe_finRotate,ite_eq_left (show last m = Fin.last (m+2) from rfl)]
  rfl

theorem lastMeet (hs : Strict (point s)) (x : src hs (last m)) :
    x.val ∈ part hs (m+2) ↔
      ((coord hs (last m) x).1,(coord hs (last m) x).2.1) ≠ (0 : ℂ × ℂ) := by
  have hi : last m ∈ Analytic.face x.val ↔ (coord hs (last m) x).1 = 0 :=
    (patch hs (last m)).face_i _ x.property
  have hj : σ m (last m) ∈ Analytic.face x.val ↔ (coord hs (last m) x).2.1 = 0 :=
    (patch hs (last m)).face_j _ x.property
  constructor
  · rintro ⟨i,hi',hx⟩ e
    have hu : last m = i ∨ last m = σ m i := (srcFace _ _ _).mp hx (hi.mpr (congrArg Prod.fst e))
    have hv : σ m (last m) = i ∨ σ m (last m) = σ m i :=
      (srcFace _ _ _).mp hx (hj.mpr (congrArg Prod.snd e))
    rw [lastNext] at hv
    have hn := nextVal i hi'
    have h₁ : (last m).val = m+2 := rfl
    have h₂ : (iC m).val = 0 := rfl
    simp only [Fin.ext_iff] at hu hv
    omega
  · intro ne
    by_cases he : σ m (last m) ∈ Analytic.face x.val
    · refine ⟨iC m,by simp [iC],(srcFace _ _ _).mpr ?_⟩
      intro k hk
      have h : k = last m ∨ k = σ m (last m) := (srcFace _ _ _).mp x.property hk
      rcases h with e|e
      · exact (ne (Prod.ext (hi.mp (e ▸ hk)) (hj.mp he))).elim
      · exact Or.inl (e.trans (lastNext m))
    · have h : 0 < (last m).val := by simp [last]
      exact earlier hs (last m) h (enters hs (last m) h x he)

def closing (hs : Strict (point s)) :
    ↥(src hs (last m) ∩ part hs (m+2)) ≃ₜ {p : ℂ × ℂ // p ≠ 0} × Cstar :=
  ((cut _ _).trans ((coord hs (last m)).subtype
    (q := fun p => (p.1,p.2.1) ≠ (0 : ℂ × ℂ)) (lastMeet hs))).trans P2Q.lastModel

#check cut
#print axioms cut
#check pred
#print axioms pred
#check prev
#print axioms prev
#check enters
#print axioms enters
#check earlier
#print axioms earlier
#check midMeet
#print axioms midMeet
#check factor
#print axioms factor
#check middle
#print axioms middle
#check last
#print axioms last
#check lastNext
#print axioms lastNext
#check lastMeet
#print axioms lastMeet
#check closing
#print axioms closing
end Fwd.Cover

