/-! Concrete arithmetic of lifted rays. These calculations precede the
geometric good-cone and metric arguments. -/

namespace PolarVolumes.PentagonToric

abbrev Vec := Int × Int × Int

def det (v w u : Vec) : Int :=
  v.1 * (w.2.1 * u.2.2 - w.2.2 * u.2.1) -
  v.2.1 * (w.1 * u.2.2 - w.2.2 * u.1) +
  v.2.2 * (w.1 * u.2.1 - w.2.1 * u.1)

def ray : Fin 5 → Vec
  | 0 => (0,0,1)
  | 1 => (1,0,1)
  | 2 => (3,1,1)
  | 3 => (2,4,1)
  | 4 => (0,1,1)

def completion : Fin 5 → Vec
  | 0 => (-4,1,0)
  | 1 => (-3,-1,0)
  | 2 => (-1,2,0)
  | 3 => (-1,-2,0)
  | 4 => (1,-4,0)

def nextIndex (i : Fin 5) : Fin 5 := ⟨(i.val+1)%5, Nat.mod_lt _ (by decide)⟩

theorem height_one : ∀ i : Fin 5, (ray i).2.2 = 1 := by decide

theorem full_basis_det : det (ray 0) (ray 1) (ray 2) = 1 := by decide

theorem adjacent_basis_det :
    ∀ i : Fin 5, det (ray i) (ray (nextIndex i)) (completion i) = 1 := by decide

theorem rank_minor :
    det (-13476,19166,84688) (0,-13476,19166) (-1200,8312,7312) =
    1664400587904 := by decide

theorem value_minor :
    (-4382 : Int) * (-307440) - (-48179) * 176400 = 9845977680 := by decide

def slack (i j : Fin 5) : Int :=
  det (ray i) (ray (nextIndex i)) (ray j)

theorem supports : ∀ i j : Fin 5,
    if j = i ∨ j = nextIndex i then slack i j = 0 else 0 < slack i j := by decide

end PolarVolumes.PentagonToric
