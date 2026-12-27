import Strengthening.Cells
import Wach.Hull
import RoundTwo.Bound
import Sharp.Domain

noncomputable section
namespace Strengthening
open Wach RoundTwo PolarVolumes.Area Set
variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 2400000

def planePair : Plane ≃L[ℝ] Pt ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0,x 1)
      invFun := fun x => ![x.1,x.2]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := by intro x; rfl }

theorem frame_dictionary (p : Fin n → Pt ℝ) (hp : (edgeFrame p).Genuine)
    (P : Set Plane) (he : convexHull ℝ (range (fun i => ![(p i).1,(p i).2] : Fin n → Plane)) = P) :
    (∀ z : Plane, (edgeFrame p).Inside (z 0,z 1) ↔ z ∈ interior P) ∧
    (∀ z : Plane, (edgeFrame p).polarArea (z 0,z 1) = Minimum.area P z) := by
  let v : Fin n → Plane := fun i => ![(p i).1,(p i).2]
  have hr : range (edgeFrame p).v = range p := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩,by rintro ⟨i,rfl⟩; exact ⟨i-1,by simp [edgeFrame]⟩⟩
  subst P
  constructor
  · intro z
    have h : planePair '' convexHull ℝ (range v) = convexHull ℝ (range p) := by
      rw [show planePair '' convexHull ℝ (range v) =
        convexHull ℝ (planePair '' range v) from
          planePair.toLinearEquiv.toLinearMap.toAffineMap.image_convexHull _,← range_comp]
      rfl
    change planePair z ∈ {x | (edgeFrame p).Inside x} ↔ z ∈ interior (convexHull ℝ (range v))
    rw [Frame.inside_hull _ hp,hr,← h]
    change planePair.toHomeomorph z ∈ interior (planePair.toHomeomorph '' convexHull ℝ (range v)) ↔ _
    rw [← planePair.toHomeomorph.image_interior]
    exact planePair.toHomeomorph.injective.mem_set_image
  intro z
  have h : convexHull ℝ (range ((edgeFrame p).shift (z 0,z 1))) =
      (fun x => x-z) '' convexHull ℝ (range v) := by
    have hm := ((LinearMap.id : Plane →ₗ[ℝ] Plane).toAffineMap +
      AffineMap.const ℝ Plane (-z)).image_convexHull (range v)
    change (fun x => x + -z) '' _ = convexHull ℝ ((fun x => x + -z) '' range v) at hm
    simp only [sub_eq_add_neg,hm,← range_comp]
    apply congrArg (convexHull ℝ)
    have ht : (edgeFrame p).shift (z 0,z 1) =
        (fun x : Pt ℝ => ![x.1-z 0,x.2-z 1]) ∘ (edgeFrame p).v := rfl
    rw [ht,range_comp,hr,← range_comp]
    congr 1
    funext i j
    fin_cases j <;> rfl
  unfold Frame.polarArea Minimum.area
  rw [h]
  simp only [forall_mem_image]
  rfl

theorem rational_genuine (q : Fin n → Pt ℚ) (hn : 3 ≤ n)
    (h : ∀ i, Polygon.Edge (fun j => ![(realVertices q j).1,(realVertices q j).2])
      i (finRotate n i)) :
    (edgeFrame q).Genuine ∧ (edgeFrame (realVertices q)).Genuine := by
  have hr (i j : Fin n) (a : j ≠ i) (b : j ≠ i+1) :
      0 < det (realVertices q (i+1)-realVertices q i) (realVertices q j-realVertices q i) := by
    have t := h i
    rw [finRotate_apply] at t
    exact t.2 j a b
  refine ⟨edge_genuine _ hn ?_,edge_genuine _ hn hr⟩
  intro i j a b
  have hh := hr i j a b
  simp only [Wach.det,realVertices,Prod.fst_sub,Prod.snd_sub] at hh ⊢
  exact_mod_cast hh

theorem polygon_frame {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, Polygon.RationalPoint x)
    (hn : 3 ≤ n) (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    ∃ q : Fin n → Pt ℚ, (edgeFrame q).Genuine ∧ (edgeFrame (realVertices q)).Genuine ∧
      Set.range (fun i => ![(realVertices q i).1,(realVertices q i).2] : Fin n → Plane) =
        (convexHull ℝ s).extremePoints ℝ ∧
      (∀ z : Plane, (edgeFrame (realVertices q)).Inside (z 0,z 1) ↔ z ∈ interior (convexHull ℝ s)) ∧
      (∀ z : Plane, (edgeFrame (realVertices q)).polarArea (z 0,z 1) = Minimum.area (convexHull ℝ s) z) := by
  obtain ⟨v,hi,h,hv,hb,he⟩ := Polygon.realize hs hq hn count
  choose r hr using (show ∀ i j, ∃ a : ℚ, (a:ℝ) = v i j from fun i => hv i)
  let q : Fin n → Pt ℚ := fun i => (r i 0,r i 1)
  have eq : (fun i => ![(realVertices q i).1,(realVertices q i).2] : Fin n → Plane) = v := by
    funext i j
    fin_cases j
    · exact hr i 0
    exact hr i 1
  obtain ⟨a,b⟩ := rational_genuine q hn (by rw [eq]; exact h)
  exact ⟨q,a,b,by rw [eq,he],frame_dictionary _ b _ (by rw [eq]; exact hb)⟩

end Strengthening
