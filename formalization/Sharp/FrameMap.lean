import Sharp.Base

noncomputable section
namespace Sharp.Frame
open RoundTwo.Gen MvPolynomial
variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_det (v w : V R) :
    f (det v w) = det (Prod.map f f v) (Prod.map f f w) := by simp [det]
theorem map_get (s : Param m R) (i : Index m) :
    Prod.map f f (get s i) = get (f ∘ s) i := rfl
theorem map_xx (s : Param m R) (i : Index m) :
    f (xx s i) = xx (f ∘ s) i := by simp [xx,apply_ite f]
theorem map_uu (s : Param m R) (i : Index m) :
    f (uu s i) = uu (f ∘ s) i := by simp [uu,apply_ite f]
theorem map_dx (s : Param m R) (i : Fin (m+1)) :
    f (dx s i) = dx (f ∘ s) i := by simp only [dx,map_sub,map_xx]
theorem map_prodX (s : Param m R) :
    f (prodX s) = prodX (f ∘ s) := by simp only [prodX,map_prod,map_dx]
theorem map_point (s : Param m R) (i : Index m) :
    Prod.map f f (point s i) = point (f ∘ s) i := by
  simp [point,apply_ite f,map_xx,map_uu,map_prodX]
theorem map_act (b a c p : V R) :
    Prod.map f f (act b a c p) =
      act (Prod.map f f b) (Prod.map f f a) (Prod.map f f c) (Prod.map f f p) := by
  simp [act]
theorem map_moved (s : Param m R) (i : Index m) :
    Prod.map f f (moved s i) = moved (f ∘ s) i := by
  unfold moved
  rw [map_act,map_get,map_get,map_get,map_point]
theorem map_height (s : Param m R) (i : Index m) :
    f (height s i) = height (f ∘ s) i := by
  simp only [height,map_det,map_moved]
theorem map_turn (s : Param m R) (i j k : Index m) :
    f (turn (moved s) i j k) = turn (moved (f ∘ s)) i j k := by
  have aux (v w : V R) :
      Prod.map f f (v-w) = Prod.map f f v - Prod.map f f w := by ext <;> simp
  simp only [turn,map_det,aux,map_moved]

theorem regular_of_map {s : Param m R} (h : Regular (f ∘ s)) : Regular s := by
  have aux (x : R) (hx : f x ≠ 0) : x ≠ 0 := fun e => hx (e ▸ map_zero f)
  refine ⟨aux _ ?_,aux _ ?_,fun i => aux _ ?_,fun i => aux _ ?_⟩
  · rw [map_prodX]; exact h.1
  · rw [map_det,map_get,map_get]; exact h.2.1
  · rw [map_height]; exact h.2.2.1 i
  · rw [map_turn]; exact h.2.2.2 i

theorem regular_map (hi : Function.Injective f) {s : Param m R} (h : Regular s) :
    Regular (f ∘ s) := by
  refine ⟨?_,?_,fun i => ?_,fun i => ?_⟩
  · rw [← map_prodX, map_ne_zero_iff f hi]; exact h.1
  · rw [← map_get,← map_get,← map_det,map_ne_zero_iff f hi]; exact h.2.1
  · rw [← map_height,map_ne_zero_iff f hi]; exact h.2.2.1 i
  · rw [← map_turn,map_ne_zero_iff f hi]; exact h.2.2.2 i

theorem generic_regular (hex : ∃ s : Param m ℚ, Regular s) : Regular (generic m) := by
  obtain ⟨s,h⟩ := hex
  apply regular_map (algebraMap (Params m) (K m)) (IsFractionRing.injective _ _) (s := X)
  apply regular_of_map (eval s)
  have e : (eval s) ∘ (X : Label m → Params m) = s := by ext; simp
  rw [e]
  exact h

end Sharp.Frame
