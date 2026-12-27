import Wach.LengthClear
noncomputable section
namespace Wach.Frame
variable {K : Type*} [Field K] (P : Frame K 4)

theorem gradient_chart {i j : Fin 4} (hd : det (P.w i) (P.w j) ≠ 0) (k : Fin 4) (d : Pt K) :
    dot (P.w k) d = P.du i j k * dot (P.w i) d + P.dv i j k * dot (P.w j) d := by
  unfold du dv
  field_simp
  unfold dot det
  ring

/-- Output order is i,j,k,l. -/
theorem cleared_expand (w : Residues K) (x d : Pt K) (i j k l : Fin 4)
    (he : (Finset.univ : Finset (Fin 4)) = {i,j,k,l})
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    P.cleared w x d =
    w.1 * (P.slack x i * (P.slack x j * (P.slack x k * P.slack x l))) * P.dA x d -
      P.A x * (w.2 i * (P.slack x j * (P.slack x k * P.slack x l)) * dot (P.w i) d +
        (w.2 j * (P.slack x i * (P.slack x k * P.slack x l)) * dot (P.w j) d +
        (w.2 k * (P.slack x i * (P.slack x j * P.slack x l)) * dot (P.w k) d +
        w.2 l * (P.slack x i * (P.slack x j * P.slack x k)) * dot (P.w l) d))) := by
  unfold cleared D omitD
  simp [he,hij,hik,hil,hjk,hjl,hkl,Finset.erase_insert_of_ne]

private theorem regroup (S : Length.System K) (u v du dv : K) :
    S.q * (u*(v*(S.T u v*S.W u v))) * (S.A*du+S.C*dv) -
      S.N u v * (S.a*(v*(S.T u v*S.W u v))*du +
        (S.b*(u*(S.T u v*S.W u v))*dv +
        (S.c*(u*(v*S.W u v))*(S.e*du+S.f*dv)+S.d*(u*(v*S.T u v))*(S.p*du+S.r*dv)))) =
    S.gu u v*du+S.gv u v*dv := by
  simp [Length.System.gu,Length.System.gv,Length.System.D',Length.System.B₁,Length.System.B₂]
  ring

def Ordered (i j k : Fin 4) := (j=i+1 ∧ k=i+2) ∨ (j=i+2 ∧ k=i+1)

theorem chart_eq [CharZero K] (h : P.Proper) (w : Residues K)
    {i j k : Fin 4} (ho : Ordered i j k) (hd : det (P.w i) (P.w j) ≠ 0)
    (u v : K) (d : Pt K) :
    let S := P.localPair w i j k
    P.cleared w (P.atSlacks i j u v) d =
      S.gu u v*dot (P.w i) d + S.gv u v*dot (P.w j) d := by
  intro S
  have he : (Finset.univ : Finset (Fin 4)) = {i,j,k,i+3} ∧
      i ≠ j ∧ i ≠ k ∧ i ≠ i+3 ∧ j ≠ k ∧ j ≠ i+3 ∧ k ≠ i+3 := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> decide
  obtain ⟨e,a,b,c,f,g,r⟩ := he
  obtain ⟨hu,hv,ht,hw,hn⟩ := P.coordinates h hd w k u v
  have hA : P.dA (P.atSlacks i j u v) d = S.A * dot (P.w i) d + S.C * dot (P.w j) d := by
    rw [P.dA_eq h _ _ i,P.gradient_chart hd (i+2) d]
    dsimp only [S,localPair]
    ring
  rw [P.cleared_expand w _ _ i j k (i+3) e a b c f g r,hA,hu,hv,ht,hw,hn,
    P.gradient_chart hd k d,P.gradient_chart hd (i+3) d]
  exact regroup S u v _ _

end Wach.Frame