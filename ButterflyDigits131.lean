import Butterfly131
import Mathlib.Tactic.Ring

namespace ButterflyDigits131
open Butterfly131

-- Enumeration counts configurations with multiplicity, even at equal energy.
def collect : (n : Nat) → (State n → List Nat) → List Nat
  | 0,f => f ()
  | n+1,f => collect n (fun t => f (false,t)) ++ collect n (fun t => f (true,t))

def sumPower {R : Type} [CommSemiring R] (w : R) : List Nat → R
  | [] => 0
  | e::t => w^e+sumPower w t

theorem join {R : Type} [CommSemiring R] (w : R) (l r : List Nat) :
    sumPower w (l++r)=sumPower w l+sumPower w r := by
  induction l with
  | nil => simp [sumPower]
  | cons e l ih => simp [sumPower,ih,add_assoc]

theorem shift {R : Type} [CommSemiring R] (w : R) (k : Nat) (l : List Nat) :
    sumPower w (l.map (k+·))=w^k*sumPower w l := by
  induction l with
  | nil => simp [sumPower]
  | cons e l ih => simp [sumPower,ih,pow_add,mul_add]

theorem sum_collect {R : Type} [CommSemiring R] (w : R) (n : Nat) (f : State n → List Nat) :
    sumPower w (collect n f)=total n (fun t => sumPower w (f t)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [collect,join,ih,total]

theorem length_collect (n m : Nat) (f : State n → List Nat) (h : ∀ s,(f s).length=m) :
    (collect n f).length=2^n*m := by
  induction n with
  | zero => simp [collect,h]
  | succ n ih =>
    simp only [collect,List.length_append,ih _ (fun t => h (false,t)),ih _ (fun t => h (true,t))]
    rw [pow_succ]; ring

def histories (row cap : State n → Nat) : Nat → State n → List Nat
  | 0,s => [row s+cap s]
  | h+1,s => collect n fun t => (histories row cap h t).map (row s+ham n s t+·)

theorem sum_hist {R : Type} [CommSemiring R] (w : R) (row cap : State n → Nat)
    (h : Nat) (s : State n) : sumPower w (histories row cap h s)=fixedEnd w row cap h s := by
  induction h generalizing s with
  | zero => simp [histories,fixedEnd,sumPower]
  | succ h ih => simp [histories,fixedEnd,sum_collect,shift,ih,pow_add,mul_assoc,total_scale]

theorem length_hist (row cap : State n → Nat) (h : Nat) (s : State n) :
    (histories row cap h s).length=2^(n*h) := by
  induction h generalizing s with
  | zero => simp [histories]
  | succ h ih =>
    unfold histories
    rw [length_collect n (2^(n*h)) _ (by intro t; simp [ih])]
    rw [Nat.mul_succ,pow_add,mul_comm]

def energies (h b c : Nat) :=
  let n := b*c
  let row := fun s => rowCost b c (number n s)
  let cap := fun s => capCost n (number n s)
  collect n fun s => (histories row cap h s).map (cap s+·)

theorem physical_sum {R : Type} [CommSemiring R] (w : R) (h b c : Nat) :
    sumPower w (energies h b c)=partition w h b c := by
  simp [energies,partition_direct,sum_collect,shift,sum_hist]

theorem length_energies (h b c : Nat) : (energies h b c).length=2^((h+1)*(b*c)) := by
  unfold energies
  rw [length_collect (b*c) (2^((b*c)*h)) _ (by intro s; simp [length_hist])]
  rw [Nat.succ_mul,pow_add,Nat.mul_comm h (b*c),mul_comm]

-- Removing one unit from every positive energy exposes the next base-B digit.
def descend : List Nat → List Nat
  | [] => []
  | 0::l => descend l
  | (k+1)::l => k::descend l

def count (e : Nat) : List Nat → Nat
  | [] => 0
  | k::l => (if e=k then 1 else 0)+count e l

theorem count_le (e : Nat) (l : List Nat) : count e l≤l.length := by
  induction l with
  | nil => simp [count]
  | cons k l ih => simp [count]; split <;> omega

theorem descend_len (l : List Nat) : (descend l).length≤l.length := by
  induction l with
  | nil => simp [descend]
  | cons k l ih => cases k <;> simp [descend] <;> omega

theorem descend_count (k : Nat) (l : List Nat) : count k (descend l)=count (k+1) l := by
  induction l with
  | nil => simp [descend,count]
  | cons j l ih => cases j <;> simp [descend,count,ih]

theorem peel (B : Nat) (l : List Nat) :
    sumPower B l=count 0 l+B*sumPower B (descend l) := by
  induction l with
  | nil => simp [sumPower,count,descend]
  | cons k l ih => cases k <;> simp [sumPower,count,descend,ih,pow_succ,Nat.mul_add] <;> ring

theorem no_carry (B : Nat) (l : List Nat) (limit : l.length<B) (k : Nat) :
    (sumPower B l/B^k)%B=count k l := by
  have pos : 0<B := by omega
  have hd : count 0 l<B := lt_of_le_of_lt (count_le _ _) limit
  induction k generalizing l with
  | zero =>
    rw [pow_zero,Nat.div_one,peel,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  | succ k ih =>
    have short := lt_of_le_of_lt (descend_len l) limit
    have divi : sumPower B l/B=sumPower B (descend l) := by
      rw [peel,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hd,Nat.zero_add]
    rw [pow_succ,Nat.mul_comm (B^k),←Nat.div_div_eq_div_mul,divi,
      ih (descend l) short (lt_of_le_of_lt (count_le _ _) short),descend_count]

theorem digit_counts (h b c k : Nat) :
    let B := 2^((h+1)*(b*c)+1)
    (partition B h b c / B^k)%B=count k (energies h b c) := by
  intro B
  rw [←physical_sum]
  apply no_carry
  rw [length_energies]
  dsimp only [B]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end ButterflyDigits131
