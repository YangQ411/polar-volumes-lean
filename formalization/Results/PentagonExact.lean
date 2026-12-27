import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Arithmetic witnesses for the primitive pentagon. -/
namespace PolarVolumes.PentagonExact
noncomputable section

def elim (x : ℝ) : ℝ :=
  4723920*x^11 - 5038848*x^10 - 37931328*x^9 + 25920*x^8 +
  119959623*x^7 + 73638846*x^6 - 116153502*x^5 - 134353466*x^4 -
  17137176*x^3 + 20696256*x^2 + 2681280*x - 1058400

theorem root_exists :
    ∃ x : ℝ, x ∈ Set.Ioo (1553248124934198792/1000000000000000000) (1553248124934198793/1000000000000000000) ∧ elim x = 0 := by
  have h : Continuous elim := by unfold elim; fun_prop
  have h1 : elim (1553248124934198792/1000000000000000000) < 0 := by norm_num [elim]
  have h2 : 0 < elim (1553248124934198793/1000000000000000000) := by norm_num [elim]
  exact intermediate_value_Ioo (by norm_num : (1553248124934198792:ℝ)/1000000000000000000 ≤ 1553248124934198793/1000000000000000000)
    h.continuousOn ⟨h1, h2⟩

/-- The supporting-plane inequality for one polar area summand,
with its full equality case. -/
theorem tangent (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    3 - a - b ≤ 1 / (a*b) ∧
    (3 - a - b = 1 / (a*b) ↔ a = 1 ∧ b = 1) := by
  have hp := mul_pos ha hb
  have haux : ∀ u v : ℝ, 0 < u → 0 < v → 0 ≤ (v-1)*(u*v-1) →
      (3-u-v)*(u*v) ≤ 1 ∧ ((3-u-v)*(u*v) = 1 → u = 1 ∧ v = 1) := by
    intro u v hu hv h
    have he : 1 - (3-u-v)*(u*v) = v*(u-1)^2 + (v-1)*(u*v-1) := by ring
    have k := mul_nonneg hv.le (sq_nonneg (u-1))
    constructor
    · linarith
    · intro heq
      have zu : u = 1 := by
        by_contra hne
        have hh := mul_pos hv (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        linarith
      subst u
      exact ⟨rfl, by nlinarith [sq_nonneg (v-1)]⟩
  have main : (3-a-b)*(a*b) ≤ 1 ∧ ((3-a-b)*(a*b) = 1 → a = 1 ∧ b = 1) := by
    by_cases h : 0 ≤ (b-1)*(a*b-1)
    · exact haux a b ha hb h
    · have k : 0 ≤ (a-1)*(b*a-1) := by
        rcases le_total (a*b) 1 with hab | hab
        · have hb' : 1 < b := lt_of_not_ge fun hle =>
            h (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)
        · have hb' : b < 1 := lt_of_not_ge fun hle =>
            h (mul_nonneg (by linarith) (by linarith))
          exact mul_nonneg (by nlinarith) (by nlinarith)
      have H := haux b a hb ha k
      rw [show (3-b-a)*(b*a) = (3-a-b)*(a*b) by ring] at H
      exact ⟨H.1, fun e => (H.2 e).symm⟩
  rw [le_div_iff₀ hp, eq_div_iff hp.ne']
  exact ⟨main.1, main.2, fun ⟨h,k⟩ => by rw [h,k]; norm_num⟩

def numA (x : ℝ) : ℝ := (-1200 + x * (8312 + x * (7312 + x * (-7360 + x * (-2678 + x * (-6596 + x * (-17889 + x * (25119 + x * -5670))))))))

def numB (x : ℝ) : ℝ := (-13476 + x * (19166 + x * (84688 + x * (113896 + x * (51113 + x * (-43841 + x * (-52410 + x * (-20736 + x * 19440))))))))

def numC (x : ℝ) : ℝ := (-4382 + x * (-48179 + x * (360756 + x * (-871282 + x * (1266566 + x * (5923596 + x * (2427408 + x * (-1609632 + x * -1224720))))))))

def numD (x : ℝ) : ℝ := (176400 + x * (-307440 + x * (-2354352 + x * (765852 + x * (2186827 + x * (-3081392 + x * (-1310925 + x * (2402352 + x * -74547))))))))

def s0 (x : ℝ) := numA x
def s1 (x : ℝ) := (1-x)*numB x + 2*numA x
def s2 (x : ℝ) := (10-3*x)*numB x - numA x
def s3 (x : ℝ) := (2+3*x)*numB x - 2*numA x
def s4 (x : ℝ) := x*numB x

def r0 (x : ℝ) := s1 x * s2 x * s3 x
def r1 (x : ℝ) := s2 x * s3 x * s4 x
def r2 (x : ℝ) := s3 x * s4 x * s0 x
def r3 (x : ℝ) := s4 x * s0 x * s1 x
def r4 (x : ℝ) := s0 x * s1 x * s2 x

def gx (x : ℝ) : ℝ :=
  -s0 x*(r0 x)^2 + s0 x*(r1 x)^2 + 7*(s2 x+3*s1 x)*(r2 x)^2 +
  27*(s3 x-s2 x)*(r3 x)^2 - 2*(3*s4 x+s3 x)*(r4 x)^2

def gy (x : ℝ) : ℝ :=
  -s4 x*(r0 x)^2 - (s1 x+2*s0 x)*(r1 x)^2 + 7*(s1 x-2*s2 x)*(r2 x)^2 +
  9*(s3 x+2*s2 x)*(r3 x)^2 + 4*s4 x*(r4 x)^2

def areaResidual (x : ℝ) : ℝ :=
  (numB x)^2 * numD x * (r0 x+r1 x+7*r2 x+9*r3 x+2*r4 x) -
  2*numC x*s0 x*s1 x*s2 x*s3 x*s4 x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem areaResidual_zero (x : ℝ) (hx : elim x = 0) : areaResidual x = 0 := by
  have h : areaResidual x = elim x * (1729733724166965995520 + x * (-10185590332605125975040 + x * (-23916616642544052745728 + x * (121962131302137348651264 + x * (409247303989617209978496 + x * (-249168158984353906075968 + x * (-3272749757729815100006304 + x * (-5904415511637685771744336 + x * (1714885751072651302536176 + x * (27711094957392590715377504 + x * (61336726958999922554378128 + x * (72227838290251863828966080 + x * (41720845269083895728121976 + x * (-8334887466830271623387376 + x * (-37988189660804741291521224 + x * (-43734313300375587303741156 + x * (-60683555798294352118364720 + x * (-92032604100152246968159532 + x * (-75099832005575278088062816 + x * (33589080924261467558846541 + x * (157275909504729590603074677 + x * (157318828761802471763883049 + x * (9993988705608165643982395 + x * (-138074272035835413676970842 + x * (-137266814520675651484450400 + x * (-11205384198171573764245729 + x * (87593091163114218054040611 + x * (71015275382937084531163827 + x * (-3925901060691348221426151 + x * (-40947415274876949316251846 + x * (-20830521564969486025179996 + x * (7821009870412662296884440 + x * (12361555216769592211259616 + x * (1810105328599154380086048 + x * (-3521974028549864814744768 + x * (-1584392185771988637886848 + x * (602273071279637299475712 + x * (552967110791357975377920 + x * (-153456197789908656691200 + x * (-77708536576428423168000 + x * (35152035348903137280000 + x * -3778982512658841600000))))))))))))))))))))))))))))))))))))))))) := by
    unfold areaResidual r0 r1 r2 r3 r4 s0 s1 s2 s3 s4 numA numB numC numD elim
    ring
  rw [h, hx, zero_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gx_zero (x : ℝ) (hx : elim x = 0) : gx x = 0 := by
  have h : gx x = elim x * (-3373217070880149422899200 + x * (43729600630266508847726592 + x * (-77898082956433392780435456 + x * (-672379162851983054283804672 + x * (668336178509142834445903872 + x * (7706961399866118717304747008 + x * (7258888276233546980233916928 + x * (-42216938628396659503723116288 + x * (-137584013233687646213996974080 + x * (-75686949838804723944530798592 + x * (497144578900987458669303702336 + x * (1484555508590500756758098622144 + x * (1589313205993140778518080399200 + x * (-1147305032339917563503118395424 + x * (-6691780719396819363553452463904 + x * (-10517598654998704188852387058192 + x * (-5757360638067246904025911144816 + x * (9083937834014135013435622265984 + x * (24093683744376793133781415290480 + x * (23423948128718122008676836154864 + x * (1362089873894405947549665481872 + x * (-27042044110403986490113449206088 + x * (-36319106671546938260846355002420 + x * (-15674951156627164284810427964812 + x * (17549874163423914736113815456566 + x * (33477807955002248506669496131494 + x * (19625704164522885270653418186118 + x * (-7530945078912939598838312950417 + x * (-21651717997219676694453209267851 + x * (-13656622071472040009933876091714 + x * (2971554928542901004216937570162 + x * (10744031965157512799960057084550 + x * (6127227763230996992261550910446 + x * (-1641975490764097446195737735994 + x * (-4175711250096321836618388936768 + x * (-1699198332280063236038820081465 + x * (929540736570508660069382995335 + x * (1182495954488282311162760366886 + x * (182927476983821548999997787516 + x * (-352467513937258130969965899288 + x * (-193506161726203685280713251440 + x * (47772231654987003112426096992 + x * (68971076985891763144830853440 + x * (2847785318548309268760039552 + x * (-16032380027598475561721742336 + x * (-2872731273691360885055493120 + x * (3465910077234091001892864000 + x * (226611508430395681320960000 + x * (-559196325508349797171200000 + x * (135626217059576018534400000 + x * -10494774292298268672000000)))))))))))))))))))))))))))))))))))))))))))))))))) := by
    unfold gx r0 r1 r2 r3 r4 s0 s1 s2 s3 s4 numA numB elim
    ring
  rw [h, hx, zero_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gy_zero (x : ℝ) (hx : elim x = 0) : gy x = 0 := by
  have h : gy x = elim x * (0 + x * (-34178272896014959933218816 + x * (197668212461072494604439552 + x * (687865312395470089371027456 + x * (-3015978070383019284040240128 + x * (-13454229275714888608538331648 + x * (7840594747865855526441520896 + x * (139691399202544560092313452928 + x * (259106903058136727480040096192 + x * (-329682693545175228479894433408 + x * (-2366378371269612688873592397312 + x * (-4216629882693296633363023502976 + x * (300150012381780504573209271872 + x * (17881193226565800133845703305600 + x * (43333836990970746584420983947792 + x * (50856853578972038160188656838880 + x * (9471112654919957658397771135328 + x * (-77379794804653669961824039310720 + x * (-147953043784156750982388696784864 + x * (-120770898232709723056243710555240 + x * (18917723631612817015992061492900 + x * (174378693460244333269507077848856 + x * (207772578890487906830205372555104 + x * (76324726777483337362981962189792 + x * (-110523018943765324056519952860832 + x * (-190478798620578370875839020476172 + x * (-107403908914369771886595893553465 + x * (41583349953692382632676248909430 + x * (117052119636297378241482353046558 + x * (75648211263633000358833163097806 + x * (-11066670243100333496726365552896 + x * (-53976118937672289575735740916454 + x * (-34197704769974106725384249531682 + x * (4250183679293539651218319592718 + x * (19660588688111670630747259995897 + x * (10232662940604102586142018153088 + x * (-2570829108501660496852081389264 + x * (-5517212505198821303397207721488 + x * (-1774066702177547047281186163296 + x * (1133844155487471682980521560512 + x * (1048430945517040989770062318848 + x * (48572595812150003024029198080 + x * (-279469464940643599974281101056 + x * (-91531400593432988030918777856 + x * (44065740278962064054532980736 + x * (27991797469587928323753541632 + x * (-4447654709764248241695866880 + x * (-5609710552098297725263872000 + x * (867609006267481287229440000 + x * (616043250957908371046400000 + x * (-204598123584138628300800000 + x * 17991041643939889152000000))))))))))))))))))))))))))))))))))))))))))))))))))) := by
    unfold gy r0 r1 r2 r3 r4 s0 s1 s2 s3 s4 numA numB elim
    ring
  rw [h, hx, zero_mul]

def isolator := Set.Ioo (1553248124934198792/1000000000000000000 : ℝ)
  (1553248124934198793/1000000000000000000)

theorem box (x : ℝ) (hx : x ∈ isolator) :
    1 < x ∧ x < 2 ∧ 0 < numB x ∧ 0 < numD x ∧
    (8:ℝ)/5 * numB x < numA x ∧ numA x < 17/10 * numB x := by
  obtain ⟨lo,hi⟩ := hx
  have hp : 0 ≤ x := by linarith
  have l2 := pow_le_pow_left₀ (by norm_num) lo.le 2
  have u2 := pow_le_pow_left₀ hp hi.le 2
  have l3 := pow_le_pow_left₀ (by norm_num) lo.le 3
  have u3 := pow_le_pow_left₀ hp hi.le 3
  have l4 := pow_le_pow_left₀ (by norm_num) lo.le 4
  have u4 := pow_le_pow_left₀ hp hi.le 4
  have l5 := pow_le_pow_left₀ (by norm_num) lo.le 5
  have u5 := pow_le_pow_left₀ hp hi.le 5
  have l6 := pow_le_pow_left₀ (by norm_num) lo.le 6
  have u6 := pow_le_pow_left₀ hp hi.le 6
  have l7 := pow_le_pow_left₀ (by norm_num) lo.le 7
  have u7 := pow_le_pow_left₀ hp hi.le 7
  have l8 := pow_le_pow_left₀ (by norm_num) lo.le 8
  have u8 := pow_le_pow_left₀ hp hi.le 8
  unfold numA numB numD
  constructor
  · linarith only [lo]
  constructor
  · linarith only [hi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem certificate :
    ∃ x : ℝ, x ∈ isolator ∧ elim x = 0 ∧
    0 < numB x ∧ 0 < numD x ∧
    0 < s0 x ∧ 0 < s1 x ∧ 0 < s2 x ∧ 0 < s3 x ∧ 0 < s4 x ∧
    gx x = 0 ∧ gy x = 0 ∧ areaResidual x = 0 := by
  obtain ⟨x, hx, he⟩ := root_exists
  obtain ⟨l,u,b,d,a,c⟩ := box x hx
  have xb := mul_lt_mul_of_pos_right l b
  have xu := mul_lt_mul_of_pos_right u b
  refine ⟨x, hx, he, b, d, ?_, ?_, ?_, ?_, ?_, gx_zero x he, gy_zero x he, areaResidual_zero x he⟩
  all_goals simp only [s0,s1,s2,s3,s4]; linarith

/-- Twice the rational area as a function of the five slacks. -/
def sumArea (a b c d e : ℝ) :=
  1/(e*a) + 1/(a*b) + 7/(b*c) + 9/(c*d) + 2/(d*e)

def correction (w a b u v : ℝ) := w * (b*u+a*v) / (a*b)^2

theorem pair_bound {a b u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < a+u) (hv : 0 < b+v) (hw : 0 < w) :
    w/(a*b) ≤ w/((a+u)*(b+v)) + correction w a b u v ∧
    (w/(a*b) = w/((a+u)*(b+v)) + correction w a b u v → u = 0 ∧ v = 0) := by
  have h := tangent _ _ (div_pos hu ha) (div_pos hv hb)
  have hp := div_pos hw (mul_pos ha hb)
  have l : w/(a*b) * (3-(a+u)/a-(b+v)/b) = w/(a*b) - correction w a b u v := by
    unfold correction
    field_simp
    ring
  have r : w/(a*b) * (1/(((a+u)/a)*((b+v)/b))) = w/((a+u)*(b+v)) := by
    field_simp
  have k := mul_le_mul_of_nonneg_left h.1 hp.le
  rw [l,r] at k
  refine ⟨by linarith, fun he => ?_⟩
  have m : w/(a*b) * (3-(a+u)/a-(b+v)/b) =
      w/(a*b) * (1/(((a+u)/a)*((b+v)/b))) := by rw [l,r]; linarith
  obtain ⟨h1,h2⟩ := h.2.mp (mul_left_cancel₀ hp.ne' m)
  rw [div_eq_one_iff_eq ha.ne'] at h1
  rw [div_eq_one_iff_eq hb.ne'] at h2
  exact ⟨by linarith, by linarith⟩

def linearTerm (a b c d e u v : ℝ) :=
  correction 1 e a u v + correction 1 a b v (-u+2*v) +
  correction 7 b c (-u+2*v) (-3*u-v) + correction 9 c d (-3*u-v) (3*u-2*v) +
  correction 2 d e (3*u-2*v) u

theorem global_bound {a b c d e u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (ha' : 0 < a+v) (hb' : 0 < b+(-u+2*v)) (hc' : 0 < c+(-3*u-v))
    (hd' : 0 < d+(3*u-2*v)) (he' : 0 < e+u)
    (h : linearTerm a b c d e u v = 0) :
    sumArea a b c d e ≤ sumArea (a+v) (b+(-u+2*v)) (c+(-3*u-v)) (d+(3*u-2*v)) (e+u) ∧
    (sumArea a b c d e = sumArea (a+v) (b+(-u+2*v)) (c+(-3*u-v)) (d+(3*u-2*v)) (e+u)
      → u = 0 ∧ v = 0) := by
  have p0 := pair_bound he ha he' ha' (by norm_num : (0:ℝ) < 1)
  have p1 := (pair_bound ha hb ha' hb' (by norm_num : (0:ℝ) < 1)).1
  have p2 := (pair_bound hb hc hb' hc' (by norm_num : (0:ℝ) < 7)).1
  have p3 := (pair_bound hc hd hc' hd' (by norm_num : (0:ℝ) < 9)).1
  have p4 := (pair_bound hd he hd' he' (by norm_num : (0:ℝ) < 2)).1
  unfold linearTerm at h
  unfold sumArea
  constructor
  · linarith only [p0.1,p1,p2,p3,p4,h]
  · intro H
    apply p0.2
    linarith only [p0.1,p1,p2,p3,p4,h,H]

theorem linear_zero (x u v : ℝ) (hx : elim x = 0)
    (ha : 0 < s0 x) (hb : 0 < s1 x) (hc : 0 < s2 x) (hd : 0 < s3 x) (he : 0 < s4 x) :
    linearTerm (s0 x) (s1 x) (s2 x) (s3 x) (s4 x) u v = 0 := by
  have h : linearTerm (s0 x) (s1 x) (s2 x) (s3 x) (s4 x) u v =
      -(u*gx x+v*gy x)/(s0 x*s1 x*s2 x*s3 x*s4 x)^2 := by
    unfold linearTerm correction gx gy r0 r1 r2 r3 r4
    field_simp
    ring
  rw [h, gx_zero x hx, gy_zero x hx]
  simp

theorem area_value (x : ℝ) (hx : elim x = 0)
    (ha : 0 < s0 x) (hb : 0 < s1 x) (hc : 0 < s2 x) (hd : 0 < s3 x) (he : 0 < s4 x)
    (hD : 0 < numD x) :
    (numB x)^2 * sumArea (s0 x) (s1 x) (s2 x) (s3 x) (s4 x) / 2 =
      numC x / numD x := by
  have h := areaResidual_zero x hx
  unfold areaResidual r0 r1 r2 r3 r4 at h
  unfold sumArea
  field_simp
  linarith only [h]

def slacksPositive (x y : ℝ) : Prop :=
  0 < y ∧ 0 < 1-x+2*y ∧ 0 < 10-3*x-y ∧ 0 < 2+3*x-2*y ∧ 0 < x

def rationalArea (x y : ℝ) : ℝ :=
  sumArea y (1-x+2*y) (10-3*x-y) (2+3*x-2*y) x / 2

theorem scale_area (B x y : ℝ) (hb : 0 < B) (h : slacksPositive x y) :
    B^2 * sumArea (B*y) (B*(1-x+2*y)) (B*(10-3*x-y)) (B*(2+3*x-2*y)) (B*x) / 2 =
    rationalArea x y := by
  obtain ⟨hy,h1,h2,h3,hx⟩ := h
  unfold rationalArea sumArea
  field_simp

theorem at_root (x : ℝ) (hx : x ∈ isolator) (hee : elim x = 0) :
    slacksPositive x (numA x/numB x) ∧
    rationalArea x (numA x/numB x) = numC x/numD x ∧
    ∀ X Y : ℝ, slacksPositive X Y →
      numC x/numD x ≤ rationalArea X Y ∧
      (numC x/numD x = rationalArea X Y → X = x ∧ Y = numA x/numB x) := by
  obtain ⟨l,u,b,d,a,c⟩ := box x hx
  have xb := mul_lt_mul_of_pos_right l b
  have xu := mul_lt_mul_of_pos_right u b
  have ha : 0 < s0 x := by unfold s0; linarith
  have hb : 0 < s1 x := by unfold s1; linarith
  have hc : 0 < s2 x := by unfold s2; linarith
  have hd : 0 < s3 x := by unfold s3; linarith
  have he : 0 < s4 x := by unfold s4; linarith
  have h0 : slacksPositive x (numA x / numB x) := by
    have y1 := (lt_div_iff₀ b).mpr a
    have y2 := (div_lt_iff₀ b).mpr c
    unfold slacksPositive
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have area := area_value x hee ha hb hc hd he d
  refine ⟨h0, ?_, ?_⟩
  · rw [← area, ← scale_area _ _ _ b h0]
    unfold s0 s1 s2 s3 s4
    have qa : numB x * (numA x / numB x) = numA x := by field_simp
    congr 3 <;> linarith
  · intro X Y hp
    rw [← area, ← scale_area _ _ _ b hp]
    let U := numB x*X-s4 x
    let V := numB x*Y-s0 x
    have k0 : numB x * Y = s0 x + V := by unfold V; ring
    have k1 : numB x * (1-X+2*Y) = s1 x + (-U+2*V) := by
      unfold U V s1 s0 s4
      ring
    have k2 : numB x * (10-3*X-Y) = s2 x + (-3*U-V) := by
      unfold U V s2 s0 s4
      ring
    have k3 : numB x * (2+3*X-2*Y) = s3 x + (3*U-2*V) := by
      unfold U V s3 s0 s4
      ring
    have k4 : numB x * X = s4 x + U := by unfold U; ring
    rw [k0,k1,k2,k3,k4]
    obtain ⟨hY,h1,h2,h3,hX⟩ := hp
    have m := global_bound (u := U) (v := V) ha hb hc hd he
      (k0 ▸ mul_pos b hY : 0 < s0 x + V)
      (by rw [← k1]; exact mul_pos b h1)
      (by rw [← k2]; exact mul_pos b h2)
      (by rw [← k3]; exact mul_pos b h3)
      (by rw [← k4]; exact mul_pos b hX) (linear_zero x U V hee ha hb hc hd he)
    refine ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left m.1 (sq_nonneg _)) (by norm_num), ?_⟩
    intro E
    have heq := mul_left_cancel₀ (pow_ne_zero 2 b.ne')
      ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp E)
    obtain ⟨hu,hv⟩ := m.2 heq
    unfold U s4 at hu
    unfold V s0 at hv
    constructor
    · apply mul_left_cancel₀ b.ne'
      linarith
    · rw [eq_div_iff b.ne']
      linarith

theorem unique_root : ∃! x : ℝ, x ∈ isolator ∧ elim x = 0 := by
  obtain ⟨x,hx,ex⟩ := root_exists
  refine ⟨x, ⟨hx,ex⟩, ?_⟩
  rintro z ⟨hz,ez⟩
  obtain ⟨px,vx,mx⟩ := at_root x hx ex
  obtain ⟨pz,vz,mz⟩ := at_root z hz ez
  have hv := le_antisymm (mx _ _ pz).1 (by rw [vz, ← vx]; exact (mz _ _ px).1)
  exact ((mx _ _ pz).2 hv).1

theorem rational_certificate :
    ∃ x : ℝ, x ∈ isolator ∧ elim x = 0 ∧
    slacksPositive x (numA x/numB x) ∧
    rationalArea x (numA x/numB x) = numC x/numD x ∧
    ∀ X Y : ℝ, slacksPositive X Y →
      numC x/numD x ≤ rationalArea X Y ∧
      (numC x/numD x = rationalArea X Y ↔ X = x ∧ Y = numA x/numB x) := by
  obtain ⟨x,hx,ex⟩ := root_exists
  obtain ⟨px,vx,mx⟩ := at_root x hx ex
  refine ⟨x,hx,ex,px,vx,fun X Y h => ⟨(mx _ _ h).1,(mx _ _ h).2,?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact vx.symm

theorem tight_box (x : ℝ) (hx : x ∈ isolator) :
    (164594849:ℝ)/100000000 * numB x < numA x ∧ numA x < 164594850/100000000 * numB x := by
  obtain ⟨lo,hi⟩ := hx
  have hp : 0 ≤ x := by linarith
  have l2 := pow_le_pow_left₀ (by norm_num) lo.le 2
  have u2 := pow_le_pow_left₀ hp hi.le 2
  have l3 := pow_le_pow_left₀ (by norm_num) lo.le 3
  have u3 := pow_le_pow_left₀ hp hi.le 3
  have l4 := pow_le_pow_left₀ (by norm_num) lo.le 4
  have u4 := pow_le_pow_left₀ hp hi.le 4
  have l5 := pow_le_pow_left₀ (by norm_num) lo.le 5
  have u5 := pow_le_pow_left₀ hp hi.le 5
  have l6 := pow_le_pow_left₀ (by norm_num) lo.le 6
  have u6 := pow_le_pow_left₀ hp hi.le 6
  have l7 := pow_le_pow_left₀ (by norm_num) lo.le 7
  have u7 := pow_le_pow_left₀ hp hi.le 7
  have l8 := pow_le_pow_left₀ (by norm_num) lo.le 8
  have u8 := pow_le_pow_left₀ hp hi.le 8
  unfold numA numB
  constructor <;> linarith

open Filter Topology

theorem curve_stationary (x y : ℝ) (hp : slacksPositive x y)
    (hm : ∀ X Y, slacksPositive X Y → rationalArea x y ≤ rationalArea X Y)
    (f g : ℝ → ℝ) (t : ℝ) (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hx : f t = x) (hy : g t = y) :
    HasDerivAt (fun u => rationalArea (f u) (g u)) 0 t := by
  subst x y
  obtain ⟨a,b,c,d,e⟩ := hp
  have cf := hf.continuousAt
  have cg := hg.continuousAt
  have h1 : ContinuousAt (fun u => 1-f u+2*g u) t := by
    fun_prop
  have h2 : ContinuousAt (fun u => 10-3*f u-g u) t := by
    fun_prop
  have h3 : ContinuousAt (fun u => 2+3*f u-2*g u) t := by
    fun_prop
  have hmin : IsLocalMin (fun u => rationalArea (f u) (g u)) t := by
    filter_upwards [hg.continuousAt.eventually (Ioi_mem_nhds a),
      h1.eventually (Ioi_mem_nhds b), h2.eventually (Ioi_mem_nhds c),
      h3.eventually (Ioi_mem_nhds d), hf.continuousAt.eventually (Ioi_mem_nhds e)]
      with u hu hv hw hj hk
    exact hm _ _ ⟨hu,hv,hw,hj,hk⟩
  have hdiff : DifferentiableAt ℝ (fun u => rationalArea (f u) (g u)) t := by
    unfold rationalArea sumArea
    fun_prop (disch := first | exact hf | exact hg | positivity)
  exact hmin.deriv_eq_zero ▸ hdiff.hasDerivAt

/-- Exact isolated stationary point for the explicit rational objective.
The geometric identification of that objective is the separate DATA target. -/
theorem stationaryPoint :
    ∃ x : ℝ, x ∈ isolator ∧ elim x = 0 ∧
      (∀ z, z ∈ isolator → elim z = 0 → z = x) ∧
      0 < numB x ∧ 0 < numD x ∧
      164594849/100000000 < numA x / numB x ∧ numA x / numB x < 164594850/100000000 ∧
      slacksPositive x (numA x/numB x) ∧
      gx x = 0 ∧ gy x = 0 ∧
      rationalArea x (numA x/numB x) = numC x/numD x ∧
      HasDerivAt (fun z => rationalArea z (numA x/numB x)) 0 x ∧
      HasDerivAt (fun z => rationalArea x z) 0 (numA x/numB x) := by
  obtain ⟨x,⟨hx,he⟩,hu⟩ := unique_root
  obtain ⟨hp,hv,hm⟩ := at_root x hx he
  have hl : ∀ X Y, slacksPositive X Y → rationalArea x (numA x/numB x) ≤
      rationalArea X Y := fun X Y h => hv.symm ▸ (hm X Y h).1
  obtain ⟨_,_,b,d,_,_⟩ := box x hx
  refine ⟨x,hx,he,fun z h k => hu z ⟨h,k⟩,b,d,?_,?_,hp,gx_zero x he,gy_zero x he,hv,
    curve_stationary _ _ hp hl id (fun _ => numA x/numB x) x (by fun_prop) (by fun_prop) rfl rfl,
    curve_stationary _ _ hp hl (fun _ => x) id _ (by fun_prop) (by fun_prop) rfl rfl⟩
  · exact (lt_div_iff₀ b).mpr (tight_box x hx).1
  · exact (div_lt_iff₀ b).mpr (tight_box x hx).2

end
end PolarVolumes.PentagonExact
