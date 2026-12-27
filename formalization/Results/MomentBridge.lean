import Results.Balanced
import Results.MomentImage
import Results.MonomialProper

noncomputable section
namespace PolarVolumes.Moment
open Toric Reduction Set Topology
open PentagonToric (Vec det)
variable {ι : Type} [Fintype ι] (v : ι → Vec)

theorem into_target (hv : ValidAtlas v) (x : coneShell v) : mono v x.val ∈ target v :=
  ⟨⟨point v x.val,point_single v x.val⟩,has_nonzero hv x⟩

theorem projection_iff (hv : ValidAtlas v) (x y : coneShell v) :
    coneProjection v x = coneProjection v y ↔ mono v x.val = mono v y.val :=
  ⟨mono_of_projection v x y,cone_injective hv x y⟩

def Bridge : Prop :=
  ∃ e : Punctured v ≃ₜ target v, ∀ x : coneShell v,
    (e (Quotient.mk (Setoid.ker (coneProjection v)) x)).val = mono v x.val

theorem bridge (hv : ValidAtlas v) (i j k : ι) (hd : det (v i) (v j) (v k) = 1)
    (hs : ∀ y ∈ target v, ∃ x : coneShell v, mono v x.val = y) :
    Bridge v := by
  let m := into v (target v) (into_target v hv)
  have sur : Function.Surjective m := by
    intro y
    obtain ⟨x,hx⟩ := hs y.val y.property
    exact ⟨x,Subtype.ext hx⟩
  have hn (x : shell v) : ∃ a : lattice v, a ≠ 0 ∧ mono v x.val a ≠ 0 := by
    have hx : x.val ≠ 0 := by
      intro e
      have h := x.property.1.2
      simp [e,squared] at h
    exact has_nonzero hv ⟨x.val,x.property.2,hx⟩
  have hp : IsProperMap m := mono_proper v _ _ (fun _ h => h.2) hn (has_degree i j k hd)
  have hq : IsQuotientMap m := hp.isClosedMap.isQuotientMap hp.continuous sur
  let q : coneShell v → Punctured v := Quotient.mk _
  have hq' : IsQuotientMap q := isQuotientMap_quotient_mk'
  let f : Punctured v → target v :=
    Quotient.lift m (fun x y he => Subtype.ext (mono_of_projection v x y he))
  have hfc : Continuous f := hq'.continuous_iff.mpr hq.continuous
  have bij : Function.Bijective f := by
    constructor
    · rintro x y
      obtain ⟨x,rfl⟩ := hq'.surjective x
      obtain ⟨y,rfl⟩ := hq'.surjective y
      exact fun e => Quotient.sound (cone_injective hv x y (congrArg Subtype.val e))
    · intro y
      obtain ⟨x,hx⟩ := sur y
      exact ⟨q x,hx⟩
  let e := Equiv.ofBijective f bij
  have hi : Continuous e.symm := by
    apply hq.continuous_iff.mpr
    have he : e.symm ∘ m = q := funext fun x => e.symm_apply_apply (q x)
    rw [he]
    exact hq'.continuous
  exact ⟨⟨e,hfc,hi⟩,fun _ => rfl⟩

theorem bridgeP : Bridge PentagonToric.ray :=
  bridge _ atlasP 0 1 2 PentagonToric.full_basis_det (fun _ h => surjectiveP h)

theorem bridgeH : Bridge HexagonToric.ray :=
  bridge _ atlasH 0 1 2 HexagonToric.full_basis_det (fun _ h => surjectiveH h)

end PolarVolumes.Moment
