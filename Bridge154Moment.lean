import Bridge154Estimate
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank Disjoint153 IsingPair150
open Pauli149 (Mat plus T compatible chi)
open Bridge153 (order response)
noncomputable section
namespace Bridge154
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "W" => Config J

theorem project_window (I : Type*) (f : ℕ → W → ℝ) (d : ℕ) :
    rightPath I (window f d)=window (rightLayer I f) d := by
  funext p
  induction d generalizing p with
  | zero => simp [rightPath,window]
  | succ d ih =>
    cases p with
    | nil => rfl
    | cons x p =>
      simp only [rightPath,List.map_cons,window]
      rw [←ih]
      rfl

def layers (d : ℕ) (C : ℕ → Finset J) (r : ℕ) (x : W) := chi (C (d-r)) x

def spinProduct (d : ℕ) (C : ℕ → Finset J) := window (layers d C) (d+1)

theorem window_norm {f : ℕ → W → ℝ} (hf : ∀ n x, |f n x|≤1)
    (d : ℕ) (p : List W) : |window f d p|≤1 := by
  induction d generalizing p with
  | zero => simp [window]
  | succ d ih =>
    cases p with
    | nil => simp [window]
    | cons x p =>
      rw [window,abs_mul]
      exact (mul_le_mul_of_nonneg_right (hf _ _) (abs_nonneg _)).trans
        (by rw [one_mul]; exact ih p)

theorem spin_norm (d : ℕ) (C : ℕ → Finset J) (p : List W) : |spinProduct d C p|≤1 := by
  apply window_norm
  intro n x
  rw [layers,abs_le]
  constructor <;> nlinarith [Pauli149.chi_sq (C (d-n)) x]

def item : List W → ℕ → W
  | [], _ => plus
  | x::_, 0 => x
  | _::p, i+1 => item p i

theorem window_product (f : ℕ → W → ℝ) (r : ℕ) (p : List W) (len : r≤p.length) :
    window f r p = ∏ i ∈ range r, f (r-1-i) (item p i) := by
  induction r generalizing p with
  | zero => simp [window]
  | succ r ih =>
    cases p with
    | nil => simp at len
    | cons x p =>
      rw [window,ih p (by simpa using len),prod_range_succ']
      simp only [Nat.add_sub_cancel,Nat.sub_zero,item]
      rw [mul_comm]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [show r-1-i=r-(i+1) by omega]

theorem spin_product (d : ℕ) (C : ℕ → Finset J) (p : List W) (len : d+1≤p.length) :
    spinProduct d C p = ∏ i ∈ range (d+1), ∏ j ∈ C i, spin (item p i j) := by
  rw [spinProduct,window_product _ _ _ len]
  apply prod_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [layers,show d-(d+1-1-i)=i by omega]
  rfl

def direct (R m : ℕ) (t : ℝ) (X : Mat J) (y : ℝ) (w : List J)
    (d : ℕ) (f : ℕ → W → ℝ) :=
  extract d (target R m t X y w (tick d f)) /
    deriv (response R m t X y w (fun _ _ => 1)) 0

def moment (t q : ℝ) (G : Finset (J × J)) (w : List J) (n m : ℕ)
    (y : ℝ) (d : ℕ) (C : ℕ → Finset J) :=
  direct (n+2) m t (T t q G) y w d (layers d C)

theorem direct_eq {q : ℝ} (hq : 0<q) (t : ℝ) (G : Finset (J × J)) (w : List J)
    (n m : ℕ) (y : ℝ) (d : ℕ) (f : ℕ → W → ℝ) :
    direct (n+2) m t (T t q G) y w d f =
      estimate t q G w n m y d (window f (d+1)) := by
  have den := (Bridge153.response_span (R:=n+2) (w:=w) (G:=G) (t:=t) (y:=y)
    List.mem_finRange (List.nodup_finRange m) hq).deriv
  have num := physical_mark (n+2) _ List.mem_finRange (List.nodup_finRange m)
    w t q y hq G d f
  rw [List.length_finRange] at den num
  rw [estimate,localMean,project_window,raw_starts,direct,←num,den,single_eq]
  rfl

#print axioms spin_product
#print axioms spin_norm
#print axioms direct_eq
end Bridge154
