import Tropical149

namespace Jet187
open Finset
open scoped BigOperators

def step (m : ℕ) : ℤ := if m < 2 then 2 else if m=3 then 15 else 2*(m:ℤ)^2-2

def deg : ℕ → ℤ
  | 0 => 0
  | n+1 => deg n + step n

theorem increasing : Monotone step := by
  apply monotone_nat_of_le_succ
  intro n
  unfold step
  push_cast
  by_cases h : n ≤ 3
  · have t : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases t with rfl|rfl|rfl|rfl <;> decide
  simp only [if_neg (show ¬(n+1<2) by omega),if_neg (show ¬(n<2) by omega),
    if_neg (show ¬(n+1=3) by omega),if_neg (show ¬(n=3) by omega)]
  rw [if_neg (show ¬n=2 by omega)]
  linarith [(Int.ofNat_nonneg n)]

theorem agrees (n : ℕ) :
    deg (n+4) = Tropical149.pole (n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e := (Tropical149.end_top (n+2)).2
    rw [show n.succ+4=n+4+1 by omega,deg,ih]
    have s : step (n+4) = Tropical149.filled (n+2+1) := by
      unfold step Tropical149.filled
      rw [if_neg (by omega),if_neg (by omega)]
      push_cast
      ring
    rw [s]
    rw [add_comm]
    exact eq_sub_iff_add_eq.mp e.symm

def covered (m : ℕ) (h : ℤ) : Prop :=
  h ≤ step m ∧ ∀ i < m, step i ≤ h

def charge (m : ℕ) (h : ℤ) : ℤ := 2*(m:ℤ)*h-2*deg m

theorem next_charge (m : ℕ) (h : ℤ) :
    charge (m+1) h = charge m h + 2*(h-step m) := by
  unfold charge
  rw [deg]
  push_cast
  ring

theorem supports {m : ℕ} {h : ℤ} (hm : covered m h) (k : ℕ) :
    charge k h ≤ charge m h := by
  rcases le_total m k with ge | le
  · induction k, ge using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [next_charge]
      linarith [increasing hk,hm.1]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
    have aux : ∀ i ≤ d, charge k h ≤ charge (k+i) h := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        rw [← Nat.add_assoc,next_charge]
        linarith [hm.2 (k+i) (by omega),ih (by omega)]
    rw [hd]
    exact aux d le_rfl

theorem even_tie {m : ℕ} {h : ℤ} (hm : covered m h) (k : ℕ) :
    charge k h = charge m h ↔ covered k h := by
  constructor
  · intro e
    constructor
    · linarith [supports hm (k+1),next_charge k h]
    intro i hi
    have ha := increasing (show i ≤ k-1 by omega)
    have t := next_charge (k-1) h
    rw [Nat.sub_add_cancel (by omega)] at t
    linarith [supports hm (k-1)]
  · intro hk
    exact le_antisymm (supports hm k) (supports hk m)

theorem odd_tie {m : ℕ} {h : ℤ} (hm : covered m h) (k : ℕ) :
    (2*(k:ℤ)+1)*h - charge m h ≤ deg k + deg (k+1) ∧
    ((2*(k:ℤ)+1)*h - charge m h = deg k + deg (k+1) ↔ h=step k) := by
  have p := supports hm k
  have q := supports hm (k+1)
  rw [next_charge] at q
  have r : charge k h = 2*(k:ℤ)*h-2*deg k := rfl
  rw [deg]
  refine ⟨by linarith,fun e => by linarith,?_⟩
  intro e
  have cov : covered k h := ⟨e.le,fun i hi => (increasing hi.le).trans e.ge⟩
  linarith [(even_tie hm k).mpr cov]

theorem seventh {m : ℕ} {h : ℤ} (hm : covered m h) (even : ∃ l, h=2*l) :
    7*h - charge m h ≤ 34 ∧
      (7*h - charge m h = 34 ↔ h=14 ∨ h=16) := by
  obtain ⟨l,hl⟩ := even
  have p := supports hm 3
  have q := supports hm 4
  rw [charge,show deg 3 = 10 by decide] at p
  rw [charge,show deg 4 = 25 by decide] at q
  norm_num at p q
  refine ⟨by omega,fun _ => by omega,?_⟩
  rintro (rfl|rfl)
  · have c : covered 3 14 := ⟨by decide,fun i hi =>
      (increasing (show i ≤ 2 by omega)).trans (by decide)⟩
    rw [← (even_tie hm 3).mpr c]
    decide
  · have c : covered 4 16 := ⟨by decide,fun i hi =>
      (increasing (show i ≤ 3 by omega)).trans (by decide)⟩
    rw [← (even_tie hm 4).mpr c]
    decide

theorem band_weights :
    (1 + 6*2^2 + 9*4^2 : ℕ) = 169 ∧
    (9*4^2 + 76*8^2 + 214*16^2 + 204*32^2 + (63+2^2)*64^2 : ℕ) = 543120 ∧
    ((63+2^2)*64^2 + 4*256^2 : ℕ) = 536576 := by norm_num

theorem endpoint (m : ℕ) (hm : 1 ≤ m) :
    4 * (2^(m^2-1):ℕ)^2 = 2^(2*m^2) := by
  have pos : 1 ≤ m^2 := one_le_pow_of_one_le hm _
  rw [← pow_mul,show (4:ℕ)=2^2 by decide,← pow_add]
  congr 1
  omega

#print axioms increasing
#print axioms agrees
#print axioms supports
#print axioms even_tie
#print axioms odd_tie
#print axioms seventh
#print axioms band_weights
#print axioms endpoint
end Jet187
