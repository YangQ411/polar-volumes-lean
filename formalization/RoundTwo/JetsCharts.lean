import RoundTwo.Jets
import RoundTwo.RankCoordinates

/-!
# Crossing charts and their targets

Two independent forms become u and v after a change of variables. We set
the third coordinate to 1, with no requirement that it be the old Z.
-/

noncomputable section
namespace RoundTwo.Jets
open MvPolynomial

abbrev Form (K : Type*) [Field K] := MvPolynomial (Fin 3) K

variable {K : Type*} [Field K] {F G : Form K}

/-- A choice of independent third coordinate for F,G. -/
structure Chart (F G : Form K) where
  T : Form K
  hT : T.IsHomogeneous 1
  e : Form K ≃ₐ[K] Form K
  left : e (X 0) = F
  right : e (X 1) = G
  third : e (X 2) = T

theorem chart_exists (T : Form K) (hF : F.IsHomogeneous 1) (hG : G.IsHomogeneous 1)
    (hT : T.IsHomogeneous 1) (hn : ∀ x, eval x F = 0 → eval x G = 0 → eval x T = 0 → x = 0) :
    ∃ c : Chart F G, c.T = T := by
  have hf : ∀ i, (![F, G, T] i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact hF
    · exact hG
    · exact hT
  obtain ⟨e, he⟩ := Rank.coordinates hf (fun x h => hn x (h 0) (h 1) (h 2))
  exact ⟨⟨T, hT, e, he 0, he 1, he 2⟩, rfl⟩

namespace Chart

variable (c : Chart F G)

def jet : Form K →ₐ[K] Jet K :=
  (aeval (R := K) ![(u : Jet K), v, 1]).comp c.e.symm.toAlgHom

theorem jet_coord (p : Form K) : c.jet (c.e p) = aeval ![(u : Jet K), v, 1] p := by
  simp [jet]

@[simp] theorem jet_left : c.jet F = u := by
  simpa only [c.left, aeval_X] using! c.jet_coord (X 0)

@[simp] theorem jet_right : c.jet G = v := by
  simpa only [c.right, aeval_X] using! c.jet_coord (X 1)

@[simp] theorem jet_third : c.jet c.T = 1 := by
  simpa only [c.third, aeval_X] using! c.jet_coord (X 2)

def point : Fin 3 → K := fun i => residue (c.jet (X i))

theorem residue_jet (p : Form K) : residue (c.jet p) = eval c.point p := by
  have h := aeval_unique (residue.comp c.jet)
  rw [← aeval_eq_eval]
  exact DFunLike.congr_fun h p

@[simp] theorem point_left : eval c.point F = 0 := by rw [← c.residue_jet, c.jet_left]; rfl
@[simp] theorem point_right : eval c.point G = 0 := by rw [← c.residue_jet, c.jet_right]; rfl
@[simp] theorem point_third : eval c.point c.T = 1 := by
  rw [← c.residue_jet, c.jet_third, map_one]

theorem point_ne : c.point ≠ 0 := by
  intro h
  have hz : eval c.point c.T = 0 := by
    rw [h]
    simpa using c.hT.eval_smul 0 0
  exact one_ne_zero (c.point_third.symm.trans hz)

/-- Invertible substitution commutes with the local map in corresponding charts. -/
theorem jet_comp {F' G' : Form K} (c' : Chart F' G') (a : Form K ≃ₐ[K] Form K)
    (h₀ : a F = F') (h₁ : a G = G') (h₂ : a c.T = c'.T) (p : Form K) :
    c'.jet (a p) = c.jet p := by
  have he : a.toAlgHom.comp c.e.toAlgHom = c'.e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [c.left, c.right, c.third, c'.left, c'.right, c'.third, h₀, h₁, h₂]
  obtain ⟨q, rfl⟩ := c.e.surjective p
  have eq : a (c.e q) = c'.e q := DFunLike.congr_fun he q
  rw [eq, jet_coord, jet_coord]

end Chart

def flipUV : Jet K ≃ₐ[K] Jet K :=
  let s : Jet K →ₐ[K] Jet K := lift (K := K) (A := Jet K) v u v_sq u_sq
  have hs : s.comp s = AlgHom.id K (Jet K) := by
    refine hom_ext (K := K) (A := Jet K) ?_ ?_ <;> simp [s]
  AlgEquiv.ofAlgHom s s hs hs

@[simp] theorem flipUV_u : flipUV (u : Jet K) = v := lift_u (K := K) (A := Jet K) v u v_sq u_sq
@[simp] theorem flipUV_v : flipUV (v : Jet K) = u := lift_v (K := K) (A := Jet K) v u v_sq u_sq

theorem jet_reverse (c : Chart F G) (d : Chart G F) (h : c.T = d.T) (p : Form K) :
    d.jet p = flipUV (c.jet p) := by
  have he : d.jet.comp c.e.toAlgHom =
      (flipUV.toAlgHom.comp c.jet).comp c.e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [c.left]
    · simp [c.right]
    · simp [c.third, show d.jet c.T = 1 by rw [h, d.jet_third]]
  obtain ⟨q, rfl⟩ := c.e.surjective p
  exact DFunLike.congr_fun he q

/-- Full or scalar target. Omission uses the index type of the selected pairs. -/
def Target (K : Type*) (b : Bool) := match b with
  | true => Jet K
  | false => K

instance (b : Bool) : CommRing (Target K b) := by
  cases b
  · exact inferInstanceAs (CommRing K)
  · exact inferInstanceAs (CommRing (Jet K))

instance (b : Bool) : Algebra K (Target K b) := by
  cases b
  · exact inferInstanceAs (Algebra K K)
  · exact inferInstanceAs (Algebra K (Jet K))

instance (b : Bool) : Module.Finite K (Target K b) := by
  cases b
  · exact inferInstanceAs (Module.Finite K K)
  · exact inferInstanceAs (Module.Finite K (Jet K))

theorem target_finrank (K : Type*) [Field K] (b : Bool) :
    Module.finrank K (Target K b) = if b then 4 else 1 := by
  cases b
  · exact Module.finrank_self K
  · exact finrank K

def project (b : Bool) : Jet K →ₐ[K] Target K b := by
  cases b
  · exact residue
  · exact AlgHom.id K (Jet K)

theorem project_surjective (b : Bool) :
    Function.Surjective (project (K := K) b) := by
  cases b
  · intro a
    exact ⟨algebraMap K (Jet K) (show K from a), rfl⟩
  · exact fun x => ⟨x, rfl⟩

def localMap (c : Chart F G) (b : Bool) : Form K →ₐ[K] Target K b :=
  (project b).comp c.jet

theorem localMap_full (c : Chart F G) (p : Form K) :
    localMap c true p = c.jet p := rfl

theorem localMap_scalar (c : Chart F G) (p : Form K) :
    localMap c false p = eval c.point p := c.residue_jet p


/-- Local coordinate algebra, including its action on chart polynomials. -/
theorem R8c_JET (K : Type*) [Field K] :
    (∀ p : MvPolynomial (Fin 2) K, quotientEquiv (Ideal.Quotient.mkₐ K (squares K) p) =
      aeval (R := K) ![(u : Jet K), v] p) ∧
    (basis : Fin 4 → Jet K) = ![1, u, v, u * v] ∧
    Module.finrank K (Jet K) = 4 ∧
    (∀ x : Jet K, basis.equivFun x = ![x.fst.fst, x.fst.snd, x.snd.fst, x.snd.snd]) ∧
    (u : Jet K) ^ 2 = 0 ∧ (v : Jet K) ^ 2 = 0 ∧ (u * v : Jet K) ≠ 0 ∧
    (∀ x : Jet K, IsUnit x ↔ residue x ≠ 0) ∧
    (∀ F G : Form K, ∀ c : Chart F G,
      (∀ p, c.jet (c.e p) = aeval ![(u : Jet K), v, 1] p) ∧
      (∀ p, residue (c.jet p) = eval c.point p) ∧
      (∀ F' G' : Form K, ∀ d : Chart F' G', ∀ a : Form K ≃ₐ[K] Form K,
        a F = F' → a G = G' → a c.T = d.T → ∀ p, d.jet (a p) = c.jet p)) := by
  refine ⟨quotientEquiv_mk, basis_eq, finrank K, ?_, u_sq, v_sq, uv_ne, unit_iff,
    fun _ _ c => ⟨c.jet_coord, c.residue_jet, fun _ _ => c.jet_comp⟩⟩
  intro x
  rw [basis, Module.Basis.equivFun_ofEquivFun, coeffs_apply]

end RoundTwo.Jets
