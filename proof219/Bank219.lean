import Ladder219
set_option autoImplicit false
namespace Port219
variable {R : Type} [CommRing R]

-- A pair of experiments on the same wiring. Branch length counts BOTH
-- connections (one to each side of the child).
inductive Bank (R : Type) : ℕ → Type where
| tip (oldValue newValue change : R) : Bank R 0
| fork {n : ℕ} (l r : Bank R n) : Bank R (n+1)

variable (t : R) (J : R→R) (l d : ℕ)

def Bank.read (t : R) (J : R→R) (l : ℕ) (u : Bool) : {n:ℕ}→Bank R n→R
 | _, .tip a b _ => if u then b else a
 | _, .fork x y => merge J (t^l*x.read t J l u) (t^l*y.read t J l u)

def Bank.diff : {n:ℕ}→Bank R n→R
 | _, .tip _ _ a => a
 | _, .fork x y => x.diff + y.diff

def Bank.well (t : R) (d : ℕ) : {n:ℕ}→Bank R n→Prop
 | _, .tip a b c => leading t d a b c
 | _, .fork x y => x.well t d ∧ y.well t d

theorem bankLead {n : ℕ} (b : Bank R n) (h : b.well t d)
    (unit : usable t J) (pos : 1≤l) :
    leading t (d+n*l) (b.read t J l false) (b.read t J l true) b.diff := by
  have hl : ∀z:R,t ∣ t^l*z := by
    have a : t ∣ t^l := by simpa using pow_dvd_pow t pos
    intro z
    exact dvd_mul_of_dvd_left a _
  induction b with
  | tip a b c =>
    simp only [Bank.read,Bank.diff,zero_mul,add_zero,if_true,Bool.false_eq_true,if_false]
    exact h
  | @fork n x y ix iy =>
    rw [Bank.well] at h
    rw [Bank.read,Bank.read,Bank.diff,Nat.add_mul,one_mul,←Nat.add_assoc]
    exact mergeLead _ _ _ _ _ _ _ _ _ unit (hl _) (hl _) (hl _) (hl _)
      (leadDelay _ _ _ _ _ l (ix h.1)) (leadDelay _ _ _ _ _ l (iy h.2))

#print axioms bankLead
end Port219
