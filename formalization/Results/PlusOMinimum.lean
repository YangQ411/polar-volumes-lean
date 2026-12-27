import Results.PlusOExact
import Results.HGlobalWitness
noncomputable section
namespace PolarVolumes.Plus.Octic
open Area
open PentagonExact (correction pair_bound)
open Analytic.LinkIntegral
set_option maxHeartbeats 6000000
set_option maxRecDepth 4500
def center (x : ℝ) : Plane := ![x/3,(numB x/denC x)/3]

def twice (a b c d e : ℝ) := 1/(e*a)+3/(a*b)+3/(b*c)+2/(c*d)+1/(d*e)
def lin (a b c d e u v : ℝ) :=
  correction 1 e a u (-u+v) + correction 3 a b (-u+v) (-4*u+v) +
  correction 3 b c (-4*u+v) (u-v) + correction 2 c d (u-v) (3*u-v) +
  correction 1 d e (3*u-v) u

theorem tangent {a b c d e u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (ha' : 0 < a+(-u+v)) (hb' : 0 < b+(-4*u+v)) (hc' : 0 < c+(u-v))
    (hd' : 0 < d+(3*u-v)) (he' : 0 < e+u) (h : lin a b c d e u v = 0) :
    twice a b c d e ≤ twice (a+(-u+v)) (b+(-4*u+v)) (c+(u-v)) (d+(3*u-v)) (e+u) ∧
    (twice a b c d e = twice (a+(-u+v)) (b+(-4*u+v)) (c+(u-v)) (d+(3*u-v)) (e+u)
      → u = 0 ∧ v = 0) := by
  have p := pair_bound he ha he' ha' (by norm_num : (0:ℝ) < 1)
  have q := (pair_bound ha hb ha' hb' (by norm_num : (0:ℝ) < 3)).1
  have r := (pair_bound hb hc hb' hc' (by norm_num : (0:ℝ) < 3)).1
  have s := (pair_bound hc hd hc' hd' (by norm_num : (0:ℝ) < 2)).1
  have t := (pair_bound hd he hd' he' (by norm_num : (0:ℝ) < 1)).1
  unfold lin at h
  unfold twice
  constructor
  · linarith only [p.1,q,r,s,t,h]
  · intro H
    obtain ⟨l,k⟩ := p.2 (by linarith only [p.1,q,r,s,t,h,H])
    exact ⟨l,by linarith⟩

theorem scaled (w : Plane) (L : ℝ) (hL : 0 < L) (hw : w ∈ interior fan.body) :
    fan.polarArea w = L^2 *
    twice (L*(1-w 0+w 1)) (L*(1-4*w 0+w 1)) (L*(2+w 0-w 1))
      (L*(2+3*w 0-w 1)) (L*(1+w 0))/2 := by
  rw [formula w hw]
  have h := (inside w).mp hw
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  norm_num [rationalArea,slacks,twice] at a b c d e ⊢
  field_simp

theorem at_root (x : ℝ) (hi : x ∈ interval) (hx : elim x = 0) :
    PolarMinimum fan (center x) ∧ 2*fan.polarArea (center x)/27 = numU x / denV x := by
  obtain ⟨c,t,a,b,g,d,e,_⟩ := box x hi
  let L := 3*denC x
  have hL : 0 < L := by unfold L; positivity
  have id0 : L*(1-center x 0+center x 1) = s0 x := by
    norm_num [center,L]; field_simp; unfold denC numB s0; ring
  have id1 : L*(1-4*center x 0+center x 1) = s1 x := by
    norm_num [center,L]; field_simp; unfold denC numB s1; ring
  have id2 : L*(2+center x 0-center x 1) = s2 x := by
    norm_num [center,L]; field_simp; unfold denC numB s2; ring
  have id3 : L*(2+3*center x 0-center x 1) = s3 x := by
    norm_num [center,L]; field_simp; unfold denC numB s3; ring
  have id4 : L*(1+center x 0) = s4 x := by
    norm_num [center,L]; unfold denC s4; ring
  have hz : center x ∈ interior fan.body := by
    apply (inside _).mpr
    intro i
    apply pos_of_mul_pos_right _ hL.le
    fin_cases i <;> norm_num [slacks] <;> first | exact id0.symm ▸ a | exact id1.symm ▸ b | exact id2.symm ▸ g | exact id3.symm ▸ d | exact id4.symm ▸ e
  have val := scaled _ L hL hz
  rw [id0,id1,id2,id3,id4] at val
  refine ⟨⟨hz,?_⟩,?_⟩
  · intro w hw
    let u := L * (w 0 - center x 0)
    let v := L * (w 1 - center x 1)
    have eq : lin (s0 x) (s1 x) (s2 x) (s3 x) (s4 x) u v =
        (u*gx x + v*gy x)/(s0 x*s1 x*s2 x*s3 x*s4 x)^2 := by
      unfold lin correction gx gy r0 r1 r2 r3 r4
      field_simp
      <;> ring
    rw [gx_zero x hx,gy_zero x hx] at eq
    simp only [mul_zero,add_zero,zero_div] at eq
    have k := (inside _).mp hw
    have q0 : L*(1-w 0+w 1) = s0 x+(-u+v) := by rw [← id0]; unfold u v; ring
    have q1 : L*(1-4*w 0+w 1) = s1 x+(-4*u+v) := by rw [← id1]; unfold u v; ring
    have q2 : L*(2+w 0-w 1) = s2 x+(u-v) := by rw [← id2]; unfold u v; ring
    have q3 : L*(2+3*w 0-w 1) = s3 x+(3*u-v) := by rw [← id3]; unfold u v; ring
    have q4 : L*(1+w 0) = s4 x+u := by rw [← id4]; unfold u; ring
    obtain ⟨le,un⟩ := tangent a b g d e
      (q0 ▸ mul_pos hL (k 0)) (q1 ▸ mul_pos hL (k 1)) (q2 ▸ mul_pos hL (k 2))
      (q3 ▸ mul_pos hL (k 3)) (q4 ▸ mul_pos hL (k 4)) eq
    have sw := scaled w L hL hw
    rw [q0,q1,q2,q3,q4] at sw
    refine ⟨?_,⟨?_,by rintro rfl; rfl⟩⟩
    · rw [val,sw]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (sq_nonneg L)) (by norm_num)
    · intro H
      rw [val,sw] at H
      obtain ⟨l,m⟩ := un (mul_left_cancel₀ (pow_ne_zero 2 hL.ne') ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp H))
      exact plane_ext (sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left hL.ne'))
        (sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left hL.ne'))
  · rw [val]
    have h := res_zero x hx
    unfold res r0 r1 r2 r3 r4 at h
    unfold L twice
    field_simp
    <;> linarith only [h]

theorem polarMinimum :
    (∃ x ∈ interval, elim x = 0 ∧ PolarMinimum fan (center x) ∧
      2*fan.polarArea (center x)/27 = numU x / denV x) ∧
    (∀ w ∈ frontier fan.body, Filter.Tendsto fan.polarArea
      (nhdsWithin w (interior fan.body)) Filter.atTop) := by
  obtain ⟨x,h,e⟩ := exists_root
  exact ⟨⟨x,h,e,at_root x h e⟩,fan.boundary⟩
#print axioms polarMinimum
end PolarVolumes.Plus.Octic
