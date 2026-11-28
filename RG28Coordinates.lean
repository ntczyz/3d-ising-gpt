import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace RG28Coordinates
structure V where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
def dot (v w : V) := v.a*w.a+v.b*w.b+v.c*w.c+v.d*w.d
def minor (a b c d e f g h i : ℝ) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def normal (x y z : V) : V :=
  ⟨minor x.b y.b z.b x.c y.c z.c x.d y.d z.d,
  -minor x.a y.a z.a x.c y.c z.c x.d y.d z.d,
  minor x.a y.a z.a x.b y.b z.b x.d y.d z.d,
  -minor x.a y.a z.a x.b y.b z.b x.c y.c z.c⟩
theorem orthogonal (x y z : V) :
    dot (normal x y z) x = 0 ∧ dot (normal x y z) y = 0 ∧ dot (normal x y z) z = 0 := by
  unfold dot normal minor
  dsimp
  constructor
  · ring
  constructor <;> ring

-- Columns of the physical orbit operator, scaled once by q^4.
def colA (q : ℝ) : V := ⟨1+q^4,q^2*(q+q^3),2*q^4,2*q^6⟩
def colB (q : ℝ) : V := ⟨4*(q+q^3),q^2*(1+q^4+6*q^2),4*q^2*(q+q^3),4*q^4*(q+q^3)⟩
def colC (q : ℝ) : V := ⟨4*q^2,2*q^2*(q+q^3),q^2*(1+q^4+2*q^2),4*q^6⟩
def colD (q : ℝ) : V := ⟨2*q^2,q^2*(q+q^3),2*q^4,q^4*(1+q^4)⟩
def applyCols (a b c d w : V) : V :=
  ⟨a.a*w.a+b.a*w.b+c.a*w.c+d.a*w.d,a.b*w.a+b.b*w.b+c.b*w.c+d.b*w.d,
   a.c*w.a+b.c*w.b+c.c*w.c+d.c*w.d,a.d*w.a+b.d*w.b+c.d*w.c+d.d*w.d⟩
def step (q : ℝ) := applyCols (colA q) (colB q) (colC q) (colD q)
def dual (r : ℝ) (b c d : V) : V :=
  normal ⟨-b.a,r-b.b,-b.c,-b.d⟩ ⟨-c.a,-c.b,r-c.c,-c.d⟩ ⟨-d.a,-d.b,-d.c,r-d.d⟩
def polynomial (r : ℝ) (a b c d : V) :=
  dot (dual r b c d) ⟨r-a.a,-a.b,-a.c,-a.d⟩

theorem universal (r : ℝ) (a b c d w : V) :
    dot (dual r b c d) (applyCols a b c d w) =
    r*dot (dual r b c d) w - polynomial r a b c d*w.a := by
  obtain ⟨hb,hc,hd⟩ := orthogonal
    (⟨-b.a,r-b.b,-b.c,-b.d⟩ : V) ⟨-c.a,-c.b,r-c.c,-c.d⟩ ⟨-d.a,-d.b,-d.c,r-d.d⟩
  change dot (dual r b c d) _ = 0 at hb hc hd
  unfold polynomial dot applyCols at *
  dsimp only at *
  linear_combination -w.b * hb - w.c * hc - w.d * hd

def coord (q r : ℝ) := dual r (colB q) (colC q) (colD q)
def charpoly (q r : ℝ) := polynomial r (colA q) (colB q) (colC q) (colD q)
theorem exactStep (q r : ℝ) (w : V) :
    dot (coord q r) (step q w) = r*dot (coord q r) w-charpoly q r*w.a :=
  universal r (colA q) (colB q) (colC q) (colD q) w
def evolve (q : ℝ) (w : V) : Nat → V
  | 0 => w
  | n+1 => step q (evolve q w n)
theorem telescopes (q r : ℝ) (hr : charpoly q r=0) (w : V) (n : Nat) :
    dot (coord q r) (evolve q w n) = r^n*dot (coord q r) w := by
  induction n with
  | zero => simp [evolve]
  | succ n ih => simp [evolve,exactStep,hr,ih,pow_succ]; ring
theorem ratio (q r s : ℝ) (hr : charpoly q r=0) (hs : charpoly q s=0)
    (w : V) (n : Nat) :
    dot (coord q r) (evolve q w n) / dot (coord q s) (evolve q w n) =
    (r/s)^n*(dot (coord q r) w/dot (coord q s) w) := by
  rw [telescopes q r hr, telescopes q s hs,div_pow]
  ring
-- At q=1/2, scaling the transfer by 256 gives this integral characteristic.
theorem integralPoint (x : ℝ) :
    256^4*charpoly (1/2) (x/256) =
    x^4-553*x^3+47592*x^2-716688*x+1679616 := by
  unfold charpoly polynomial dual normal dot minor colA colB colC colD
  dsimp
  ring

-- Reduction mod 11 has no root and no factorization into two monic quadratics.
theorem modEleven :
    ((List.range 11).any (fun x => (x^4+8*x^3+6*x^2+6*x+4)%11 == 0)) = false ∧
    ((List.range 121).any (fun i => (List.range 121).any (fun j =>
       let a := i/11
       let b := i%11
       let c := j/11
       let d := j%11
       (a+c)%11==8 && (b+a*c+d)%11==6 && (a*d+b*c)%11==6 && (b*d)%11==4))) = false := by
  native_decide
end RG28Coordinates


