import Lean

namespace StripSymmetry

-- Map between axial and tilted coordinates. The height period survives the shear.
def tilt (s : Int → Int → Int → α) (x y h : Int) := s x y (h-x-y)
def untilt (s : Int → Int → Int → α) (x y z : Int) := s x y (z+x+y)
theorem shear_inverse (s : Int → Int → Int → α) :
    untilt (tilt s) = s ∧ tilt (untilt s) = s := by
  constructor <;> funext x y z <;> simp only [untilt, tilt] <;> congr 1 <;> omega

theorem shear_period (s : Int → Int → Int → α) (n : Int)
    (per : ∀ x y z, s x y (z+n) = s x y z) (x y h : Int) :
    tilt s x y (h+n) = tilt s x y h := by
  unfold tilt
  rw [show h+n-x-y = (h-x-y)+n by omega, per]

-- The three incoming tilted edges give precisely the three axial bonds.
theorem shear_edges (s : Int → Int → Int → α) (x y z : Int) :
    let h := x+y+z
    (tilt s x y (h-1), tilt s (x-1) y (h-1), tilt s x (y-1) (h-1)) =
    (s x y (z-1), s (x-1) y z, s x (y-1) z) := by
  dsimp [tilt]
  rw [show x+y+z-1-x-y = z-1 by omega,
      show x+y+z-1-(x-1)-y = z by omega,
      show x+y+z-1-x-(y-1) = z by omega]

-- A block is an orbit, and src is any row. Products and sums below
-- only need an additive commutative monoid and right distributivity.
section Orbits
variable {R : Type} [OfNat R 0] [Add R] [Mul R]
class Laws (R : Type) [OfNat R 0] [Add R] [Mul R] : Prop where
  zeroAdd (a : R) : 0+a = a
  assoc (a b c : R) : (a+b)+c = a+(b+c)
  zeroMul (a : R) : 0*a = 0
  distrib (a b c : R) : (a+b)*c = a*c+b*c
variable [Laws R]
open Laws

def total (xs : List α) (f : α → R) := xs.foldr (fun x acc => f x + acc) 0

private theorem total_append (xs ys : List α) (f : α → R) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total, zeroAdd]
  | cons x xs ih => change f x + total (xs ++ ys) f = (f x + total xs f) + total ys f
                    rw [ih, assoc]

private theorem total_scale (xs : List α) (f : α → R) (b : R) :
    total xs (fun x => f x*b) = total xs f * b := by
  induction xs with
  | nil => simp [total, zeroMul]
  | cons x xs ih => change f x*b + total xs (fun x => f x*b) = (f x + total xs f)*b
                    rw [ih, distrib]

-- Orbit values v are copied to all members by the labels in the list.
theorem orbit_action (blocks : List (β × List α)) (w : α → R) (v : β → R) :
    total (blocks.bind (fun b => b.2.map (fun t => (b.1,t))))
          (fun t => w t.2 * v t.1) =
    total blocks (fun b => total b.2 w * v b.1) := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    change total (b.2.map (fun t => (b.1,t)) ++ bs.bind (fun c => c.2.map (fun t => (c.1,t)))) (fun t => w t.2 * v t.1) = _
    rw [total_append, ih]
    change _ + _ = total b.2 w * v b.1 + _
    congr 1
    rw [← total_scale]
    generalize b.2 = xs
    induction xs with
    | nil => rfl
    | cons t ts h =>
      change w t * v b.1 + _ = w t * v b.1 + _
      exact congrArg (w t * v b.1 + ·) h

end Orbits
-- Work in a nonnegative coefficient type, e.g. the nonnegative reals.
-- This is the scalar power-sum inequality used for both transverse cuts.
section TraceBounds
variable {R : Type} [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [LE R] [Laws R]
class NonnegLaws (R : Type) [OfNat R 0] [OfNat R 1] [Add R] [Mul R] [LE R] : Prop where
  refl (a : R) : a ≤ a
  trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c
  left (a b : R) : a ≤ a+b
  right (a b : R) : b ≤ a+b
  addMono {a b c d : R} : a ≤ b → c ≤ d → a+c ≤ b+d
  mulMono {a b c d : R} : a ≤ b → c ≤ d → a*c ≤ b*d

def powN (a : R) : Nat → R
  | 0 => 1
  | n+1 => a * powN a n

variable [NonnegLaws R]
open NonnegLaws

private theorem pow_mono {a b : R} (ab : a ≤ b) (m : Nat) : powN a m ≤ powN b m := by
  induction m with
  | zero => exact refl _
  | succ m ih => exact mulMono ab ih

private theorem term_bound (xs : List R) (a : R) (ha : a ∈ xs) :
    a ≤ total xs id := by
  induction xs with
  | nil => cases ha
  | cons b bs ih =>
    cases List.mem_cons.mp ha with
    | inl eq => subst a; exact left _ _
    | inr mem => exact trans (ih mem) (right _ _)

private theorem sum_le (xs : List R) (f g : R → R)
    (h : ∀ a, a ∈ xs → f a ≤ g a) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact refl _
  | cons a as ih =>
    exact addMono (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem trace_power_bound (xs : List R) (m : Nat) :
    total xs (fun t => powN t (m+1)) ≤ powN (total xs id) (m+1) := by
  have h := sum_le xs (fun a => a * powN a m) (fun a => a * powN (total xs id) m)
    (fun a ha => mulMono (refl a) (pow_mono (term_bound xs a ha) m))
  change _ ≤ total xs id * powN (total xs id) m
  rw [← total_scale xs id]
  exact h

end TraceBounds
#print axioms shear_inverse
#print axioms shear_edges
#print axioms orbit_action
#print axioms trace_power_bound
end StripSymmetry



