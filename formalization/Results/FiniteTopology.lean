import Results.FiniteGeneration
import Results.MomentImage
import Mathlib.Topology.Algebra.MvPolynomial

noncomputable section
namespace PolarVolumes.Moment
open Set Topology
variable {A : Type} [AddCommMonoid A]

def characters (A : Type) [AddCommMonoid A] : Set (A → ℂ) :=
  {x | x 0 = 1 ∧ ∀ a b, x (a + b) = x a * x b}

def onGenerators (G : Finset A) (S : Set (A → ℂ)) (x : S) : G → ℂ :=
  fun i => x.val i.val

theorem reconstruction (G : Finset A) (hg : AddSubmonoid.closure (G : Set A) = ⊤) :
    ∃ p : A → MvPolynomial G ℂ, ∀ a, ∀ x ∈ characters A,
      MvPolynomial.eval (fun i : G => x i.val) (p a) = x a := by
  have aux (a : A) : ∃ p : MvPolynomial G ℂ, ∀ x ∈ characters A,
      MvPolynomial.eval (fun i : G => x i.val) p = x a := by
    have ha : a ∈ AddSubmonoid.closure (G : Set A) := hg.symm ▸ AddSubmonoid.mem_top _
    induction ha using AddSubmonoid.closure_induction with
    | mem a h => exact ⟨MvPolynomial.X ⟨a,h⟩,fun x _ => MvPolynomial.eval_X _⟩
    | zero => exact ⟨1,fun x hx => (map_one _).trans hx.1.symm⟩
    | add a b _ _ ia ib =>
      obtain ⟨p,hp⟩ := ia
      obtain ⟨q,hq⟩ := ib
      exact ⟨p*q,fun x hx => by rw [map_mul,hp x hx,hq x hx,hx.2]⟩
  exact Classical.axiomOfChoice aux

theorem generator_embedding (G : Finset A) (hg : AddSubmonoid.closure (G : Set A) = ⊤)
    (S : Set (A → ℂ)) (h : S ⊆ characters A) : IsEmbedding (onGenerators G S) := by
  obtain ⟨p,hp⟩ := reconstruction G hg
  let r : (G → ℂ) → (A → ℂ) := fun y a => MvPolynomial.eval y (p a)
  have hr : Continuous r := continuous_pi (fun a => MvPolynomial.continuous_eval (p a))
  have he : r ∘ onGenerators G S = Subtype.val := by
    funext x a
    exact hp a x.val (h x.property)
  apply IsEmbedding.of_comp _ hr
  · rw [he]; exact IsEmbedding.subtypeVal
  · exact continuous_pi (fun i => (continuous_apply i.val).comp continuous_subtype_val)


open Toric AddMonoidAlgebra
open PentagonToric (Vec)

theorem algebra_generators (G : Finset A) (hg : AddSubmonoid.closure (G : Set A) = ⊤) :
    Algebra.adjoin ℂ (range fun i : G => single i.val (1 : ℂ)) = ⊤ := by
  let B := Algebra.adjoin ℂ (range fun i : G => single i.val (1 : ℂ))
  have hall (a : A) : single a (1 : ℂ) ∈ B := by
    have ha : a ∈ AddSubmonoid.closure (G : Set A) := hg.symm ▸ AddSubmonoid.mem_top _
    induction ha using AddSubmonoid.closure_induction with
    | mem a h => exact Algebra.subset_adjoin ⟨⟨a,h⟩,rfl⟩
    | zero => exact B.one_mem
    | add a b _ _ ia ib => simpa only [single_mul_single,one_mul] using B.mul_mem ia ib
  apply top_unique
  intro x hx
  clear hx
  change x ∈ B
  induction x using AddMonoidAlgebra.induction_on with
  | of a => exact hall a
  | add a b ha hb => exact B.add_mem ha hb
  | smul c x h => exact B.toSubmodule.smul_mem c h

def FiniteTopology (S : Set (A → ℂ)) : Prop :=
  ∃ G : Finset A, AddSubmonoid.closure (G : Set A) = ⊤ ∧
    Algebra.adjoin ℂ (range fun i : G => single i.val (1 : ℂ)) = ⊤ ∧
    (∃ e : S ≃ₜ range (onGenerators G S), ∀ x : S, ∀ i : G, (e x).val i = x.val i.val) ∧
    (∃ p : A → MvPolynomial G ℂ, ∀ a (x : S), MvPolynomial.eval (onGenerators G S x) (p a) = x.val a)

theorem finite_topology (S : Set (A → ℂ))
    (h : ∀ x ∈ S, x 0 = 1 ∧ ∀ a b, x (a + b) = x a * x b)
    (hfg : AddMonoid.FG A) : FiniteTopology S := by
  obtain ⟨G,hg⟩ := AddMonoid.isAddFG_iff.mp hfg
  have hc : S ⊆ characters A := fun x hx => h x hx
  obtain ⟨p,hp⟩ := reconstruction G hg
  exact ⟨G,hg,algebra_generators G hg,⟨(generator_embedding G hg S hc).toHomeomorph,fun x i => rfl⟩,
    ⟨p,fun a x => hp a x.val (hc x.property)⟩⟩

theorem target_characters {ι : Type} (v : ι → Vec) : target v ⊆ characters (lattice v) := by
  rintro x ⟨⟨F,hF⟩,_⟩
  change ∀ a, charValue F a = x a at hF
  rw [← funext hF]
  exact ⟨char_zero F,char_add F⟩

theorem finiteTopologyP : FiniteTopology (target PentagonToric.ray) :=
  finite_topology _ (fun _ hx => target_characters _ hx) pentagon_fg.1

theorem finiteTopologyH : FiniteTopology (target HexagonToric.ray) :=
  finite_topology _ (fun _ hx => target_characters _ hx) hexagon_fg.1

end PolarVolumes.Moment
