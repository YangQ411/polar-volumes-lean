import Fwd.SmallCircle
import Fwd.Initial
import LinkTopology
import Fwd.CloseProd
import Fwd.CloseMap
open CategoryTheory P2Q P2T P2Link
noncomputable section
namespace Fwd.Step
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem patchSub (e : Y ≃ₜ ℂ × ℂ × Cstar) : Subsingleton (H 2 Y) :=
  ⟨fun _ _ => (Close.cylinder 2 e).injective (SmallCircle.circle.1.elim _ _)⟩

abbrev inA (A B : Set Y) : C(↥(A∩B),A) := Small.incl Set.inter_subset_left
abbrev inB (A B : Set Y) : C(↥(A∩B),B) := Small.incl Set.inter_subset_right
abbrev j (A B : Set Y) : C(A,↥(A∪B)) := Small.incl Set.subset_union_left
abbrev k (A B : Set Y) : C(B,↥(A∪B)) := Small.incl Set.subset_union_right
abbrev ker (A B : Set Y) := LinearMap.ker (P2T.signed 1 (inA A B) (inB A B))

theorem extend (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (hA : Subsingleton (H 2 A)) (hB : push 2 (inB A B) = 0)
    {n d : ℕ} (old : betti B n)
    (fd : FiniteDimensional ℚ (ker A B)) (hd : Module.finrank ℚ (ker A B) = d) :
    betti ↥(B ∪ A) (n+d) := by
  rw [Set.union_comm]
  obtain ⟨δ,hw,hr,hp⟩ := Small.openCover A B ha hb 1
  have inj : Function.Injective (push 2 (k A B)).hom := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have hy : ((0 : H 2 A),x) ∈ LinearMap.ker (Small.total 2 (j A B) (k A B)) := by
      change (push 2 (j A B)).hom 0 + (push 2 (k A B)).hom x = 0
      rw [map_zero,zero_add]
      exact hx
    rw [← hp 2] at hy
    obtain ⟨u,hu⟩ := hy
    have ez : -((push 2 (inB A B)).hom u) = x := congrArg Prod.snd hu
    rw [hB] at ez
    simpa using ez.symm
  have he : LinearMap.ker δ = LinearMap.range (push 2 (k A B)).hom := by
    apply hw.trans
    have z : (push 2 (j A B)).hom = 0 := by
      apply LinearMap.ext
      intro x
      rw [hA.elim x 0,map_zero,LinearMap.zero_apply]
    change LinearMap.range (push 2 (j A B)).hom ⊔ _ = _
    rw [z,LinearMap.range_zero,bot_sup_eq]
  have fx : FiniteDimensional ℚ (H 2 B) := old.1
  have fk : FiniteDimensional ℚ δ.ker := by rw [he]; infer_instance
  have fr : FiniteDimensional ℚ δ.range := by rw [hr]; exact fd
  have ft : FiniteDimensional ℚ (Submodule.comap δ δ.range) := by infer_instance
  have fa : FiniteDimensional ℚ (H 2 ↥(A ∪ B)) :=
    Module.Finite.of_surjective (Submodule.comap δ δ.range).subtype
      (fun x => ⟨⟨x,LinearMap.mem_range_self δ x⟩,rfl⟩)
  have r := δ.finrank_range_add_finrank_ker
  have dr : Module.finrank ℚ δ.range = d := by rw [hr]; exact hd
  rw [dr,he,LinearMap.finrank_range_of_inj inj, old.2,add_comm] at r
  exact ⟨fa,r.symm⟩

theorem firstHom (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (m : ↥(A∩B) ≃ₜ ℂ × Cstar × Cstar)
    (h : Function.Surjective (P2T.signed 1 (inA A B) (inB A B))) :
    Subsingleton (H 1 ↥(A∪B)) := by
  let _ := starPath
  let _ := m.symm.pathConnectedSpace
  obtain ⟨δ,hw,hr,hp⟩ := Small.openCover A B ha hb 0
  have i : Function.Injective (P2T.signed 0 (inA A B) (inB A B)) :=
    fun _ _ e => Close.zeroInj (inA A B) (congrArg Prod.fst e)
  have d := LinearMap.range_eq_bot.mp (hr.trans (LinearMap.ker_eq_bot.mpr i))
  have z : Small.total 1 (j A B) (k A B) = 0 :=
    LinearMap.ker_eq_top.mp ((hp 1).symm.trans (LinearMap.range_eq_top.mpr h))
  have all : LinearMap.range (Small.total 1 (j A B) (k A B)) = ⊤ := by
    unfold Small.total
    rw [LinearMap.range_coprod]
    rw [d, LinearMap.ker_zero] at hw
    exact hw.symm
  rw [z,LinearMap.range_zero] at all
  exact ⟨fun x y => by
    have t (a : H 1 ↥(A∪B)) : a = 0 :=
      show a ∈ (⊥ : Submodule ℚ (H 1 ↥(A∪B))) from all.symm ▸ (show a ∈ (⊤ : Submodule ℚ (H 1 ↥(A∪B))) from trivial)
    rw [t x,t y]⟩

theorem patchOne (e : Y ≃ₜ ℂ × ℂ × Cstar) :
    FiniteDimensional ℚ (H 1 Y) ∧ Module.finrank ℚ (H 1 Y) = 1 :=
  have _ := SmallCircle.circle.2.1
  ⟨Module.Finite.of_injective (Close.cylinder 1 e).toLinearMap (Close.cylinder 1 e).injective,
    (Close.cylinder 1 e).finrank_eq.trans SmallCircle.circle.2.2⟩

theorem middleOne (m : Y ≃ₜ ℂ × Cstar × Cstar) :
    FiniteDimensional ℚ (H 1 Y) ∧ Module.finrank ℚ (H 1 Y) = 2 :=
  have _ := Close.middle.1
  ⟨Module.Finite.of_injective (Close.homeo 1 m).toLinearMap (Close.homeo 1 m).injective,
    (Close.homeo 1 m).finrank_eq.trans Close.middle.2⟩

theorem grow (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (e : A ≃ₜ ℂ × ℂ × Cstar) (m : ↥(A∩B) ≃ₜ ℂ × Cstar × Cstar)
    (zero : push 2 (inB A B) = 0) {n d : ℕ} (old : betti B n)
    (fd : FiniteDimensional ℚ (H 1 B))
    (dim : d + Module.finrank ℚ (H 1 B) = 1)
    (sur : Function.Surjective (P2T.signed 1 (inA A B) (inB A B))) :
    betti ↥(B ∪ A) (n+d) ∧ Subsingleton (H 1 ↥(B∪A)) := by
  have fd' := (middleOne m).1
  have fd'' := (patchOne e).1
  have t := (P2T.signed 1 (inA A B) (inB A B)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, Module.finrank_prod,
    (patchOne e).2,(middleOne m).2] at t
  have hd : Module.finrank ℚ (ker A B) = d := by
    unfold ker
    omega
  exact ⟨extend A B ha hb (patchSub e) zero old (by infer_instance) hd,
    Set.union_comm A B ▸ firstHom A B ha hb m sur⟩

theorem first (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (e : A ≃ₜ ℂ × ℂ × Cstar) (d : B ≃ₜ ℂ × ℂ × Cstar)
    (m : ↥(A∩B) ≃ₜ ℂ × Cstar × Cstar)
    (p : ∀ x : ↥(A∩B), (e ⟨x.val,x.property.1⟩).2.2 = (m x).2.1)
    (q : ∀ x : ↥(A∩B), (d ⟨x.val,x.property.2⟩).2.2 = (m x).2.2) :
    betti ↥(A ∪ B) 0 ∧ Subsingleton (H 1 ↥(A∪B)) := by
  have z := patchSub d
  have zero : push 2 (inB A B) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact z.elim _ _
  rw [Set.union_comm]
  exact grow A B ha hb e m zero (n := 0) (d := 0)
    ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩ (patchOne d).1
    (by rw [zero_add,(patchOne d).2])
    (signedOnto one_ne_zero e d m P2Union.base _ _ p q)

theorem attach (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (e : A ≃ₜ ℂ × ℂ × Cstar) (m : ↥(A∩B) ≃ₜ ℂ × Cstar × Cstar)
    (proj : ∀ x : ↥(A∩B), (e ⟨x.val,x.property.1⟩).2.2 = (m x).2.2)
    (zero : push 2 (inB A B) = 0) {n : ℕ} (old : betti B n ∧ Subsingleton (H 1 B)) :
    betti ↥(B ∪ A) (n+1) ∧ Subsingleton (H 1 ↥(B∪A)) := by
  have z := old.2
  apply grow A B ha hb e m zero old.1 (by infer_instance)
      (by rw [Module.finrank_zero_of_subsingleton,add_zero])
  let s := P2T.other e m P2Union.base
  have sec : push 1 s ≫ push 1 (inA A B) = 𝟙 (H 1 A) := by
    rw [← compose,← unitMap]
    apply cylinderEq 1 e
    intro x
    change (e ⟨(s x).val,(s x).property.1⟩).2.2 = (e x).2.2
    rw [proj]
    simp [s,P2T.other]
  rintro ⟨x,y⟩
  refine ⟨(push 1 s).hom x,Prod.ext ?_ (z.elim _ _)⟩
  change (push 1 s ≫ push 1 (inA A B)).hom x = x
  rw [sec]
  rfl

theorem close (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (e : A ≃ₜ ℂ × ℂ × Cstar) (m : ↥(A∩B) ≃ₜ Close.Shape)
    (proj : ∀ x : ↥(A∩B), (e ⟨x.val,x.property.1⟩).2.2 = (m x).2)
    {n : ℕ} (old : betti B n) : betti ↥(B∪A) n := by
  have z : Subsingleton (H 2 ↥(A ∩ B)) :=
    ⟨fun _ _ => (Close.homeo 2 m).injective (Close.vanishing.elim _ _)⟩
  have zero : push 2 (inB A B) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [z.elim x 0,map_zero,map_zero]
  have i : Function.Injective (P2T.signed 1 (inA A B) (inB A B)) :=
    fun _ _ h => Close.lastInjective m e (inA A B) proj (congrArg Prod.fst h)
  have hker : ker A B = ⊥ := LinearMap.ker_eq_bot.mpr i
  exact extend A B ha hb (patchSub e) zero (d := 0) old
    (by rw [hker]; infer_instance) (by rw [hker]; simp)

#check patchSub
#print axioms patchSub
#check inA
#print axioms inA
#check inB
#print axioms inB
#check j
#print axioms j
#check k
#print axioms k
#check ker
#print axioms ker
#check extend
#print axioms extend
#check firstHom
#print axioms firstHom
#check patchOne
#print axioms patchOne
#check middleOne
#print axioms middleOne
#check grow
#print axioms grow
#check first
#print axioms first
#check attach
#print axioms attach
#check close
#print axioms close
end Fwd.Step
