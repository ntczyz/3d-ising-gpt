import Cross188
import Frontier188
import Certificate188

/-! The coefficient on the third diagonal. In the physical application
the next correction is the fourth coefficient of a normalized band
(I + tH(t)) between two regular readouts, so its fifth difference vanishes. -/
namespace Next188
open Rows188 Transfer188 Frontier188
open Shell188 Cross188

theorem three (f g : ℕ → ℤ) (k n : ℕ) (x y : ℤ)
    (h : f n = g n+x) (one : f (n+1) = g (n+1)+y)
    (two : f (n+2) = g (n+2)+24)
    (late : ∀ j, n+2<j → f j = g j) :
    dif f k n = dif g k n+x-(k:ℤ)*y+12*k*((k:ℤ)-1) := by
  induction k with
  | zero => simp [dif,h]
  | succ k ih =>
    rw [dif,dif,ih,pulses f g k (n+1) y 24 one two late,Nat.cast_succ]
    ring

def core : List ℤ := [12968,28680,48056,40352,12992]
def addRow : List ℤ := [4016,6752,5920,2672,496]
def bulk : List ℤ := [16984,35432,53976,43024,13488]

theorem two_shell (n : ℕ) :
    J 1 n = 496*heights (n+2) 4 - 304*heights (n+2) 3 - 128*heights (n+2) 1 := by
  norm_num [J,allPairs,sameFirst,B,F,trim,Finset.sum_range_succ,Nat.choose]
  ring

theorem one_shell (n : ℕ) :
    J 0 n = 144*heights (n+2) 2 - 112*heights (n+2) 1 := by
  norm_num [J,allPairs,sameFirst,B,F,trim,Finset.sum_range_succ,Nat.choose]
  ring

theorem hstep (k i n m : ℕ) :
    dif (fun x => heights (x+m) (i+1)) (k+1) n =
     - dif (fun x => heights (x+(m+1)) i) k n := by
  induction k generalizing n with
  | zero =>
    simp only [dif]
    rw [show n+1+m=n+m+1 by omega,show n+(m+1)=n+m+1 by omega,
        ← lower (n+m) i,neg_sub]
  | succ k ih =>
    rw [dif,ih,ih,dif,neg_sub_neg,neg_sub]

theorem hvanish (k i n m : ℕ) (h : i<k) :
    dif (fun x => heights (x+m) i) k n = 0 := by
  induction k generalizing i n m with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      have e : (fun x => heights (x+m) 0) = fun _ => (1:ℚ) := by
        funext x
        simp [heights]
      rw [e]
      clear e h ih
      induction k generalizing n with
      | zero => simp [dif]
      | succ k hj => rw [dif,hj,hj,sub_self]
    | succ i => rw [hstep,ih _ _ _ (by omega),neg_zero]

theorem hsum (k n m : ℕ) (a b c : ℚ) (i j l : ℕ) :
    dif (fun x => a*heights (x+m) i - b*heights (x+m) j - c*heights (x+m) l) k n =
      a*dif (fun x => heights (x+m) i) k n - b*dif (fun x => heights (x+m) j) k n -
      c*dif (fun x => heights (x+m) l) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [dif,ih]; ring

theorem outer_degree (n : ℕ) : dif (J 1) 5 n=0 := by
  rw [show J 1 = fun n => 496*heights (n+2) 4-304*heights (n+2) 3-128*heights (n+2) 1
     from funext two_shell,hsum,hvanish 5 4 _ _ (by decide),hvanish 5 3 _ _ (by decide),
     hvanish 5 1 _ _ (by decide)]
  ring

def raw : List ℤ := [-4816,5408,53784,178648,431328,876144]
def lift (v : ℤ) (n : ℕ) := v + (2*(n:ℤ)+13)*q (n+1) -
    12*(2*(n:ℤ)+13)*(2*(n:ℤ)+12)
def read (n : ℕ) := lift (raw.getD n 0) n

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem interior : Certificate188.block read 0 6 = Certificate188.block (gen core) 0 6 := by
  decide

theorem bulk_start :
    Certificate188.run 13 ((-264432:ℤ)::Certificate188.diag12.take 13) = [-800] ∧
    lift (-800) 0 = 16984 ∧ gen bulk 5 = 1231584 := by decide

theorem outer (n : ℕ) : (gen addRow n : ℚ) = J 1 n := by
  let i : ℤ →+ ℚ := (Int.castRingHom ℚ).toAddMonoidHom
  have hz (m : ℕ) : dif (fun x => i (gen addRow x)) 5 m = 0 := by
    rw [dif_map,gen_degree _ _ _ (by decide),map_zero]
  have hh (j : ℕ) (hj : j<5) : (gen addRow j:ℚ) = J 1 j := by
    rw [two_shell]
    have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases e with h|h|h|h|h <;> subst j <;>
      norm_num [heights,Nat.choose,gen,addRow,state,step,hd]
  have extend (k m : ℕ) (bound : ∀ j, j<k → (gen addRow j:ℚ)=J 1 j)
      (late : ∀ j, dif (fun x => i (gen addRow x)) k j = dif (J 1) k j) :
      (gen addRow m:ℚ) = J 1 m := by
    induction k generalizing m with
    | zero => exact late m
    | succ k ih =>
      apply ih m (fun j hj => bound j (by omega))
      intro j
      induction j with
      | zero =>
        have aux (l a : ℕ) (ha : a+l < k+1) :
            dif (fun x => i (gen addRow x)) l a = dif (J 1) l a := by
          induction l generalizing a with
          | zero => exact bound a ha
          | succ l il =>
            rw [dif,dif,il _ (by omega),il _ (by omega)]
        exact aux k 0 (by omega)
      | succ j h =>
        have e := late j
        rw [dif,dif,h] at e
        exact sub_right_inj.mp e
  exact extend 5 n hh (fun j => (hz j).trans (outer_degree j).symm)

/-- The physical low-order inputs are isolated in the hypotheses.
Only five of six measured distances are used, leaving n=5 for a test. -/
theorem all_n (f g : ℕ → ℤ)
    (inner : ∀ j, j<5 → f j=read j)
    (degree : ∀ n, dif f 5 n=0)
    (increment : ∀ j, (g j:ℚ)=(f j:ℚ)+J 1 j) :
    ∀ n, g n = gen bulk n := by
  have h (j : ℕ) : f j = gen core j := by
    apply unique f (gen core) 5 0 _ _ j
    · intro i hi
      exact (inner i hi).trans (Certificate188.block_eq read (gen core) 0 6
        interior i (by omega) (by omega))
    · intro k
      rw [degree, gen_degree core 5 _ (by decide)]
  have hg (j : ℕ) : g j = f j + gen addRow j := by
    have e := increment j
    rw [← outer] at e
    exact_mod_cast e
  apply unique g (gen bulk) 5 0
  · intro j hj
    rw [hg,h]
    apply Certificate188.block_eq (fun i => gen core i + gen addRow i) (gen bulk)
      0 5 (by decide) j (by omega) hj
  · intro j
    have e : g = fun i => f i + (1:ℤ)*gen addRow i := by
      funext i
      rw [hg,one_mul]
    rw [e,combine,degree,gen_degree addRow 5 _ (by decide),gen_degree bulk 5 _ (by decide)]
    ring

#print axioms three
#print axioms one_shell
#print axioms two_shell
#print axioms outer_degree
#print axioms interior
#print axioms bulk_start
#print axioms outer
#print axioms all_n
end Next188
