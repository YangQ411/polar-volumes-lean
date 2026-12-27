import Results.OpenLinear
import Results.OpenRatio
import Results.LiftedCover
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted Filter
open scoped Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 110000
variable {E Q ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def eval2 (u v : E) : Hess E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Grad E) u)

def combine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c d e f g h : V →L[ℝ] ℝ) : Block (V →L[ℝ] ℝ) :=
  ⟨(1/4:ℝ) • (a+b),(1/4:ℝ) • (c+d),(1/4:ℝ) • (e+f),(1/4:ℝ) • (g-h)⟩

def wirtinger (u v y z : E) : Block (Hess E →L[ℝ] ℝ) :=
  combine (V:=Hess E) (eval2 u u) (eval2 v v) (eval2 y y) (eval2 z z)
    (eval2 u y) (eval2 v z) (eval2 u z) (eval2 v y)

def levi (u v y z : E) (H : Hess E) : Block ℝ :=
  ⟨(1/4)*(H u u + H v v),(1/4)*(H y y + H z z),
    (1/4)*(H u y + H v z),(1/4)*(H u z - H v y)⟩

variable (A : Cover ι E Q) (α : ℝ)

def hessianMap : A.TwoSpace α →L[ℝ] Field (A.weight α) (Hess E) :=
  (ContinuousLinearMap.snd ℝ (Field (A.weight α) (Grad E)) (Field (A.weight α) (Hess E))).comp
    ((ContinuousLinearMap.snd ℝ (A.ZeroSpace α) _).comp
      (jets (A.weight α) A.point A.U A.coord).subtypeL)

theorem levi_from_field {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace K] [DiscreteTopology K] {w : K → K → ℝ}
    (D : X →L[ℝ] Field w (Hess E)) (u v y z : E) :
    ∃ H : Block (X →L[ℝ] X0 w id), ∀ k x, atInc H k x = levi u v y z ((D k).val.1 x) := by
  let L := wirtinger u v y z
  obtain ⟨a,ha⟩ := bound_linear (V:=Hess E) (E:=X) w D L.a
  obtain ⟨b,hb⟩ := bound_linear (V:=Hess E) (E:=X) w D L.d
  obtain ⟨c,hc⟩ := bound_linear (V:=Hess E) (E:=X) w D L.c
  obtain ⟨e,he⟩ := bound_linear (V:=Hess E) (E:=X) w D L.e
  refine ⟨⟨a,b,c,e⟩,?_⟩
  intro k x
  simp only [atInc,ha,hb,hc,he]
  rfl

theorem bound_field {K V : Type} [TopologicalSpace K] [DiscreteTopology K] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : K → K → ℝ) (L : V →L[ℝ] ℝ) :
    ∃ M : Field w V →L[ℝ] X0 w id, ∀ b x, val (M b) x = L (b.val.1 x) :=
  bound_linear (E:=Field w V) (V:=V) w (ContinuousLinearMap.id ℝ (Field w V)) L

theorem levi_maps (u v y z : E) :
    ∃ H : Block (A.TwoSpace α →L[ℝ] X0 (A.weight α) id),
      ∀ (k : A.TwoSpace α) (x : A.Site),
        (⟨val (H.a k) x, val (H.d k) x, val (H.c k) x, val (H.e k) x⟩ : Block ℝ)
          = levi u v y z (k.val.2.2.val.1 x) := by
  let L := wirtinger u v y z
  let D := hessianMap A α
  obtain ⟨a,ha⟩ := bound_field (V:=Hess E) (A.weight α) L.a
  obtain ⟨b,hb⟩ := bound_field (V:=Hess E) (A.weight α) L.d
  obtain ⟨c,hc⟩ := bound_field (V:=Hess E) (A.weight α) L.c
  obtain ⟨e,he⟩ := bound_field (V:=Hess E) (A.weight α) L.e
  refine ⟨⟨a.comp D,b.comp D,c.comp D,e.comp D⟩,?_⟩
  intro k x
  simp only [ContinuousLinearMap.comp_apply,ha,hb,hc,he]
  rfl

#print axioms levi_maps
end PolarVolumes.OpenPath