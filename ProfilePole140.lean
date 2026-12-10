import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.Basic

namespace ProfilePole140

/-- All possible compressed positive words, allowing spare slots. -/
def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => [] :: ([1,2,3,4] : List ℕ).bind (fun k => (words n).map (k :: ·))

def variationFrom (prev : ℕ) : List ℕ → ℕ
  | [] => prev
  | k :: rest => (k-prev)+(prev-k)+variationFrom k rest

def compressed : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest => (a != b) && compressed (b::rest)

def terminalShoulder : List ℕ → ℕ
  | 2 :: _ => 1
  | 1 :: 2 :: _ => 1
  | _ => 0

def peak (w : List ℕ) := w.foldr max 0

/-- With peak <= 3, only the level 2 denominators are resonant at -1.
Each terminal shoulder removes a power, also when its cap has defects. -/
def bound (h : ℕ) (w : List ℕ) :=
  if w.count 2=0 then 0 else
    w.count 2 + (h-variationFrom 0 w) - terminalShoulder w - terminalShoulder w.reverse

theorem per_word_check :
    ((words 7).all fun w =>
      !(compressed w && decide (variationFrom 0 w ≤ 8) && decide (peak w ≤ 3))
        || decide (bound 8 w ≤ (if variationFrom 0 w=4 ∧ peak w=2 then 3 else 2)))
      = true := by native_decide

theorem six_check :
    ((words 5).all fun w =>
      !(compressed w && decide (variationFrom 0 w ≤ 6) && decide (peak w ≤ 2))
        || decide (bound 6 w ≤ (if variationFrom 0 w=4 ∧ peak w=2 then 1 else 0)))
      = true := by native_decide

theorem arm_cancel {F : Type*} [Field F] (u : F) (h : 1-u ≠ 0) :
    1+2*(u/(1-u))=(1+u)/(1-u) := by
  field_simp
  ring

/-- Primitive-length budget and independently dressed terminal sides.
Nonminimal terminal contributions of respective excess a,b can cost at
most a,b powers of the cancellation. -/
theorem count_after_caps (interior n r a b sides gain : ℕ)
    (hr : interior+a+b ≤ r) (hg : sides ≤ gain+a+b) :
    n + interior - gain ≤ n + r - sides := by omega

#print axioms per_word_check
#print axioms six_check
#print axioms arm_cancel
#print axioms count_after_caps

def gap (a b : ℕ) := (a-b)+(b-a)
def cost (a b : ℕ) : List ℕ → ℕ
  | [] => gap a b
  | x::xs => gap a x + cost x b xs

def separated (a b : ℕ) : List ℕ → Prop
  | [] => a ≠ b
  | x::xs => a ≠ x ∧ separated x b xs

theorem cost_lower (a b : ℕ) (xs : List ℕ) : gap a b ≤ cost a b xs := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := ih x
    simp only [cost, gap] at h ⊢
    omega

theorem cost_parity (a b : ℕ) (xs : List ℕ) : (cost a b xs + a + b) % 2 = 0 := by
  induction xs generalizing a with
  | nil => simp only [cost,gap]; omega
  | cons x xs ih =>
    have h := ih x
    simp only [cost,gap]
    omega

/-- Distinct successive visits to positive even levels cost at least two
in variation. It also works for returning to the same even level. -/
theorem inter_resonance (a b : ℕ) (xs : List ℕ)
    (sep : separated (2*a) (2*b) xs) : 2 ≤ cost (2*a) (2*b) xs := by
  have p := cost_parity (2*a) (2*b) xs
  have pos : 0 < cost (2*a) (2*b) xs := by
    cases xs with
    | nil => simp only [cost,gap,separated] at *; omega
    | cons x xs =>
      have e := sep.1
      simp only [cost,gap]
      omega
  omega

def exposed (b : ℕ) (xs : List ℕ) : ℕ :=
  if b=1 ∧ (xs=[] ∨ xs=[1]) then 1 else 0

/-- Before the first positive even level, every internal plateau is odd.
Cost two is possible only for the two shapes paired in arm_cancel. -/
theorem endpoint_variation (b : ℕ) (xs : List ℕ) (hb : 0 < b)
    (odd : ∀ x ∈ xs, x % 2=1) (sep : separated 0 (2*b) xs) :
    4 ≤ cost 0 (2*b) xs + 2 * exposed b xs := by
  have lo := cost_lower 0 (2*b) xs
  have pa := cost_parity 0 (2*b) xs
  simp only [gap, Nat.zero_sub, Nat.sub_zero, zero_add] at lo
  unfold exposed
  split_ifs with e
  · omega
  · by_contra bad
    have b1 : b=1 := by omega
    subst b
    cases xs with
    | nil => simp at e
    | cons x xs =>
      have ox := odd x (by simp)
      have remain := cost_lower x 2 xs
      simp only [cost] at bad pa
      have hx : x=1 := by simp only [gap] at *; omega
      subst x
      cases xs with
      | nil => simp at e
      | cons y ys =>
        have oy := odd y (by simp)
        have ne := sep.2.1
        have tail := cost_lower y 2 ys
        simp only [cost,gap] at bad tail pa
        omega

/-- After charging exterior cancellations, only one resonant plateau with
two exposed ends can attain h-5. Inputs L,R are the two actual end grades
and M is the variation of the segments between resonant plateaus. -/
theorem all_order_separation (h visits L M R eLeft eRight : ℕ)
    (hv : 0 < visits) (el : eLeft ≤ 1) (er : eRight ≤ 1)
    (hL : 4 ≤ L+2*eLeft) (hR : 4 ≤ R+2*eRight)
    (hM : 2*(visits-1) ≤ M)
    (other : 2 ≤ visits ∨ eLeft+eRight ≤ 1) :
    (visits:ℤ)+h-(L+M+R:ℕ)-eLeft-eRight ≤ (h:ℤ)-6 := by omega

#print axioms inter_resonance
#print axioms endpoint_variation
#print axioms all_order_separation
end ProfilePole140
-- BEGIN COMPUTATIONAL TABLES
namespace ProfilePole140
set_option maxHeartbeats 3000000

/-- Actual edge-count polynomial, multiplied by 96 to clear all denominators.
The profiled class has transverse degree 6, total variation 4, half-occupancy peak 2. -/
theorem certificate_6_4_2 {R : Type*} [CommRing R] (u : R) :
    (-7296*u^2*(1-u)^4*(1-u^2)^2 -
      23808*u^4*(1-u)^4*(1-u^2) -
      26112*u^6*(1-u)^4 -
      53760*u^3*(1-u)^3*(1-u^2)^2 -
      135168*u^5*(1-u)^3*(1-u^2) -
      104448*u^7*(1-u)^3 -
      109056*u^4*(1-u)^2*(1-u^2)^2 -
      208896*u^6*(1-u)^2*(1-u^2) -
      104448*u^8*(1-u)^2 -
      58368*u^5*(1-u)*(1-u^2)^2 -
      67584*u^7*(1-u)*(1-u^2) -
      12288*u^6*(1-u^2)^2) *
    (1-u)^5*(1+u)^1 =
    (1-u)^4*(1-u^2)^3 *
    ((1-u)^5*(48) + (1+u)^1*(-48 + 288*u - 8064*u^2 - 16032*u^3 + 432*u^4 - 12672*u^5)) := by
  ring

/-- Actual edge-count polynomial, multiplied by 96 to clear all denominators.
The profiled class has transverse degree 8, total variation 4, half-occupancy peak 2. -/
theorem certificate_8_4_2 {R : Type*} [CommRing R] (u : R) :
    (-63072*u^2*(1-u)^6*(1-u^2)^4 -
      901152*u^4*(1-u)^6*(1-u^2)^3 -
      3919872*u^6*(1-u)^6*(1-u^2)^2 -
      5799936*u^8*(1-u)^6*(1-u^2) -
      2959872*u^10*(1-u)^6 -
      525312*u^3*(1-u)^5*(1-u^2)^4 -
      7518336*u^5*(1-u)^5*(1-u^2)^3 -
      23808000*u^7*(1-u)^5*(1-u^2)^2 -
      28154880*u^9*(1-u)^5*(1-u^2) -
      11839488*u^11*(1-u)^5 -
      6912*u^4*(1-u)^4*(1-u^2)^4 -
      17425536*u^6*(1-u)^4*(1-u^2)^3 -
      41820672*u^8*(1-u)^4*(1-u^2)^2 -
      37582848*u^10*(1-u)^4*(1-u^2) -
      11839488*u^12*(1-u)^4 +
      6218112*u^5*(1-u)^3*(1-u^2)^4 -
      11532288*u^7*(1-u)^3*(1-u^2)^3 -
      20054016*u^9*(1-u)^3*(1-u^2)^2 -
      8945664*u^11*(1-u)^3*(1-u^2) +
      11904384*u^6*(1-u)^2*(1-u^2)^4 -
      2095104*u^8*(1-u)^2*(1-u^2)^3 -
      3022848*u^10*(1-u)^2*(1-u^2)^2 +
      8601600*u^7*(1-u)*(1-u^2)^4 +
      196608*u^9*(1-u)*(1-u^2)^3 +
      2205696*u^8*(1-u^2)^4) *
    (1-u)^7*(1+u)^3 =
    (1-u)^6*(1-u^2)^5 *
    ((1-u)^7*(204 + 90*(1+u) - 3456*(1+u)^2) + (1+u)^3*(3162 - 24798*u + 23940*u^2 - 265212*u^3 + 1108674*u^4 - 962310*u^5 + 227136*u^6 - 265536*u^7)) := by
  ring

/-- Actual edge-count polynomial, multiplied by 96 to clear all denominators.
The profiled class has transverse degree 8, total variation 6, half-occupancy peak 2. -/
theorem certificate_8_6_2 {R : Type*} [CommRing R] (u : R) :
    (835392*u^5*(1-u)^4*(1-u^2)^2 +
      1671168*u^7*(1-u)^4*(1-u^2) +
      1152000*u^9*(1-u)^4 +
      5211072*u^6*(1-u)^3*(1-u^2)^2 +
      8312832*u^8*(1-u)^3*(1-u^2) +
      4608000*u^10*(1-u)^3 +
      10165248*u^7*(1-u)^2*(1-u^2)^2 +
      11790336*u^9*(1-u)^2*(1-u^2) +
      4608000*u^11*(1-u)^2 +
      6926592*u^8*(1-u)*(1-u^2)^2 +
      3698688*u^10*(1-u)*(1-u^2) +
      1787904*u^9*(1-u^2)^2) *
    (1-u)^7*(1+u)^2 =
    (1-u)^5*(1-u^2)^4 *
    ((1-u)^7*(-144 + 3540*(1+u)) + (1+u)^2*(-3396 + 27024*u - 97188*u^2 + 211872*u^3 - 321516*u^4 + 1213968*u^5 - 186348*u^6 + 352896*u^7)) := by
  ring

/-- Actual edge-count polynomial, multiplied by 96 to clear all denominators.
The profiled class has transverse degree 8, total variation 6, half-occupancy peak 3. -/
theorem certificate_8_6_3 {R : Type*} [CommRing R] (u : R) :
    (47424*u^3*(1-u)^4*(1-u^2)^4*(1-u^3)^2 +
      139584*u^6*(1-u)^4*(1-u^2)^4*(1-u^3) +
      185088*u^9*(1-u)^4*(1-u^2)^4 +
      768768*u^5*(1-u)^4*(1-u^2)^3*(1-u^3)^2 +
      1467264*u^8*(1-u)^4*(1-u^2)^3*(1-u^3) +
      1110528*u^11*(1-u)^4*(1-u^2)^3 +
      3037632*u^7*(1-u)^4*(1-u^2)^2*(1-u^3)^2 +
      3720000*u^10*(1-u)^4*(1-u^2)^2*(1-u^3) +
      1665792*u^13*(1-u)^4*(1-u^2)^2 +
      3262464*u^9*(1-u)^4*(1-u^2)*(1-u^3)^2 +
      1723392*u^12*(1-u)^4*(1-u^2)*(1-u^3) +
      1565184*u^11*(1-u)^4*(1-u^3)^2 +
      397056*u^4*(1-u)^3*(1-u^2)^4*(1-u^3)^2 +
      1097088*u^7*(1-u)^3*(1-u^2)^4*(1-u^3) +
      1110528*u^10*(1-u)^3*(1-u^2)^4 +
      4930176*u^6*(1-u)^3*(1-u^2)^3*(1-u^3)^2 +
      8578944*u^9*(1-u)^3*(1-u^2)^3*(1-u^3) +
      5552640*u^12*(1-u)^3*(1-u^2)^3 +
      15158784*u^8*(1-u)^3*(1-u^2)^2*(1-u^3)^2 +
      16846080*u^11*(1-u)^3*(1-u^2)^2*(1-u^3) +
      6663168*u^14*(1-u)^3*(1-u^2)^2 +
      14736384*u^10*(1-u)^3*(1-u^2)*(1-u^3)^2 +
      6893568*u^13*(1-u)^3*(1-u^2)*(1-u^3) +
      6260736*u^12*(1-u)^3*(1-u^3)^2 +
      776256*u^5*(1-u)^2*(1-u^2)^4*(1-u^3)^2 +
      2239296*u^8*(1-u)^2*(1-u^2)^4*(1-u^3) +
      1665792*u^11*(1-u)^2*(1-u^2)^4 +
      7555968*u^7*(1-u)^2*(1-u^2)^3*(1-u^3)^2 +
      12774144*u^10*(1-u)^2*(1-u^2)^3*(1-u^3) +
      6663168*u^13*(1-u)^2*(1-u^2)^3 +
      19713024*u^9*(1-u)^2*(1-u^2)^2*(1-u^3)^2 +
      20037888*u^12*(1-u)^2*(1-u^2)^2*(1-u^3) +
      6663168*u^15*(1-u)^2*(1-u^2)^2 +
      17387520*u^11*(1-u)^2*(1-u^2)*(1-u^3)^2 +
      6893568*u^14*(1-u)^2*(1-u^2)*(1-u^3) +
      6260736*u^13*(1-u)^2*(1-u^3)^2 -
      138624*u^6*(1-u)*(1-u^2)^4*(1-u^3)^2 +
      612864*u^9*(1-u)*(1-u^2)^4*(1-u^3) +
      356352*u^8*(1-u)*(1-u^2)^3*(1-u^3)^2 +
      2451456*u^11*(1-u)*(1-u^2)^3*(1-u^3) +
      2231808*u^10*(1-u)*(1-u^2)^2*(1-u^3)^2 +
      2451456*u^13*(1-u)*(1-u^2)^2*(1-u^3) +
      1929216*u^12*(1-u)*(1-u^2)*(1-u^3)^2 -
      211200*u^7*(1-u^2)^4*(1-u^3)^2 -
      844800*u^9*(1-u^2)^3*(1-u^3)^2 -
      844800*u^11*(1-u^2)^2*(1-u^3)^2) *
    (1-u)^7*(1+u)^2 =
    (1-u)^4*(1-u^2)^4*(1-u^3)^3 *
    ((1-u)^7*(-252 + 3570*(1+u)) + (1+u)^2*(-3318 + 26292*u - 93954*u^2 + 250200*u^3 - 237690*u^4 + 506100*u^5 - 328590*u^6 + 246912*u^7)) := by
  ring

/-- Actual edge-count polynomial, multiplied by 96 to clear all denominators.
The profiled class has transverse degree 8, total variation 8, half-occupancy peak 2. -/
theorem certificate_8_8_2 {R : Type*} [CommRing R] (u : R) :
    (-120192*u^8*(1-u)^2 -
      480768*u^9*(1-u) -
      480768*u^10) *
    (1-u)^7*(1+u)^1 =
    (1-u)^4*(1-u^2)^3 *
    ((1-u)^7*(-939) + (1+u)^1*(939 - 7512*u + 27231*u^2 - 60096*u^3 + 92961*u^4 - 112680*u^5 + 119253*u^6 - 120192*u^7)) := by
  ring

/-- Actual edge-count polynomial, multiplied by 96 to clear all denominators.
The profiled class has transverse degree 8, total variation 8, half-occupancy peak 3. -/
theorem certificate_8_8_3 {R : Type*} [CommRing R] (u : R) :
    (-97152*u^8*(1-u)^3*(1-u^2)^2 -
      582912*u^10*(1-u)^3*(1-u^2) -
      874368*u^12*(1-u)^3 -
      118656*u^6*(1-u)^2*(1-u^2)^2*(1-u^3) -
      582912*u^9*(1-u)^2*(1-u^2)^2 -
      593280*u^8*(1-u)^2*(1-u^2)*(1-u^3) -
      2914560*u^11*(1-u)^2*(1-u^2) -
      711936*u^10*(1-u)^2*(1-u^3) -
      3497472*u^13*(1-u)^2 -
      593280*u^7*(1-u)*(1-u^2)^2*(1-u^3) -
      874368*u^10*(1-u)*(1-u^2)^2 -
      2610432*u^9*(1-u)*(1-u^2)*(1-u^3) -
      3497472*u^12*(1-u)*(1-u^2) -
      2847744*u^11*(1-u)*(1-u^3) -
      3497472*u^14*(1-u) -
      711936*u^8*(1-u^2)^2*(1-u^3) -
      2847744*u^10*(1-u^2)*(1-u^3) -
      2847744*u^12*(1-u^3)) *
    (1-u)^7*(1+u)^1 =
    (1-u)^3*(1-u^2)^3*(1-u^3)^2 *
    ((1-u)^7*(-2613) + (1+u)^1*(2613 - 20904*u + 75777*u^2 - 167232*u^3 + 258687*u^4 - 313560*u^5 + 213195*u^6 - 215808*u^7)) := by
  ring

#print axioms certificate_6_4_2
#print axioms certificate_8_4_2
#print axioms certificate_8_6_2
#print axioms certificate_8_6_3
#print axioms certificate_8_8_2
#print axioms certificate_8_8_3
end ProfilePole140
