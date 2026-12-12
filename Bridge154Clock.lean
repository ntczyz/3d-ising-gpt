import Bridge154Insert
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge154
variable {α : Type*}

-- For b=n+1 arrivals, none waits for the start, some r has r arrivals left.
abbrev Clock (n : ℕ) := Option (Fin (n+1))
def doneAt (n : ℕ) : Clock n := some 0
def entered (n : ℕ) : Sq (Clock n) := gate Option.isSome

def tick (n : ℕ) (f : ℕ → α → ℝ) (x : α) : Sq (Clock n) := fun i j =>
  match i with
  | none => (if j=none then 1 else 0) + (if j=some (Fin.last n) then f n x else 0)
  | some r => if h : 0 < r.val then
      (if j=some (⟨r.val-1,by omega⟩ : Fin (n+1)) then f (r.val-1) x else 0)
    else (if j=some 0 then 1 else 0)

def window (f : ℕ → α → ℝ) : ℕ → List α → ℝ
  | 0, _ => 1
  | _+1, [] => 0
  | r+1, x::w => f r x * window f r w

def starts (n : ℕ) (f : ℕ → α → ℝ) : List α → List α → ℝ
  | [], _ => 0
  | x::p, q => window f (n+1) (x::(p++q)) + starts n f p q

variable {n : ℕ}

theorem tick_wait (f : ℕ → α → ℝ) (x : α) (A : Sq (Clock n)) (j : Clock n) :
    (tick n f x * A) none j = A none j + f n x * A (some (Fin.last n)) j := by
  simp [Matrix.mul_apply,tick,add_mul,sum_add_distrib,ite_mul]

theorem tick_done (f : ℕ → α → ℝ) (x : α) (A : Sq (Clock n)) (j : Clock n) :
    (tick n f x * A) (doneAt n) j = A (doneAt n) j := by
  simp [Matrix.mul_apply,tick,doneAt,ite_mul]

theorem tick_read (f : ℕ → α → ℝ) (x : α) (A : Sq (Clock n)) (j : Clock n)
    (r : ℕ) (hr : r+1 < n+1) :
    (tick n f x * A) (some ⟨r+1,hr⟩) j = f r x * A (some ⟨r,by omega⟩) j := by
  simp [Matrix.mul_apply,tick,ite_mul]

theorem read_path (n : ℕ) (f : ℕ → α → ℝ) (p q : List α)
    (r : ℕ) (hr : r<n+1) :
    (walk (tick n f) p * entered n * walk (tick n f) q) (some ⟨r,hr⟩) (doneAt n)
      = window f r (p++q) := by
  have marked (v : List α) (s : ℕ) (hs : s<n+1) :
      walk (tick n f) v (some ⟨s,hs⟩) (doneAt n) = window f s v := by
    induction v generalizing s with
    | nil => cases s <;> simp [walk,doneAt,window,Matrix.one_apply,Fin.ext_iff]
    | cons x v ih =>
      cases s with
      | zero =>
        rw [walk,show some (⟨0,hs⟩ : Fin (n+1)) = doneAt n from rfl,tick_done]
        exact ih 0 hs
      | succ s =>
        rw [walk,tick_read,ih,window]
  induction p generalizing r with
  | nil =>
    rw [walk,one_mul,entered,gate,Matrix.diagonal_mul]
    simp [marked]
  | cons x p ih =>
    rw [walk,mul_assoc,mul_assoc,List.cons_append]
    cases r with
    | zero =>
      rw [show some (⟨0,hr⟩ : Fin (n+1)) = doneAt n from rfl,tick_done,←mul_assoc]
      exact ih 0 hr
    | succ r => rw [tick_read,←mul_assoc,ih,window]

theorem read_starts (n : ℕ) (f : ℕ → α → ℝ) (p q : List α) :
    (walk (tick n f) p * entered n * walk (tick n f) q) none (doneAt n) = starts n f p q := by
  induction p with
  | nil => simp [walk,entered,gate,Matrix.diagonal_mul,starts]
  | cons x p ih =>
    rw [walk,mul_assoc,mul_assoc,tick_wait,←mul_assoc,ih]
    have h := read_path n f p q n (Nat.lt_succ_self n)
    rw [show (Fin.last n) = ⟨n,Nat.lt_succ_self n⟩ from rfl,h,starts,window,add_comm]

#print axioms read_path
#print axioms read_starts
end Bridge154
