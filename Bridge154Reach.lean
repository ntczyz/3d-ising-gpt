import Bridge154Series
import Bridge154Top
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank
open Pauli149 (Mat plus T)
noncomputable section
namespace Bridge154
variable {I α : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

def Pref (n : ℕ) (F : List α → ℝ) :=
  ∀ (p q : List α), n ≤ p.length → F (p++q)=F p

def look (F : List α → ℝ) : List α → List α → ℝ
  | [], _ => 0
  | x::p, q => F (x::(p++q)) + look F p q

def reach (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (n : ℕ) (F : List U → ℝ) :=
  ∑ q ∈ pack plus (words R l) n, law M z q * F q

def raw (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (n : ℕ) (F : List U → ℝ) :=
  reach M z R l n (fun q => single M z R l (fun p => look F p q))

def localMean (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (n : ℕ) (F : List U → ℝ) :=
  raw M z R l n F / single M z R l span

theorem window_pref (f : ℕ → α → ℝ) (n : ℕ) : Pref n (window f n) := by
  intro p q h
  induction n generalizing p with
  | zero => simp [window]
  | succ n ih =>
    cases p with
    | nil => simp at h
    | cons x p => rw [List.cons_append,window,window,ih p (by simpa using h)]

theorem look_pref {F : List α → ℝ} {n : ℕ} (pre : Pref (n+1) F) (p v q : List α)
    (len : n≤v.length) : look F p (v++q) = look F p v := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [look,look,ih,←List.append_assoc,←List.cons_append,pre]
    simp only [List.length_append,List.length_cons]
    omega

theorem look_starts (n : ℕ) (f : ℕ → α → ℝ) (p q : List α) :
    look (window f (n+1)) p q = starts n f p q := by
  induction p with
  | nil => rfl
  | cons x p ih => rw [look,starts,ih]

theorem raw_starts (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (n : ℕ) (f : ℕ → U → ℝ) :
    raw M z R l n (window f (n+1)) = sumStarts M z R l n f := by
  unfold raw reach
  simp only [single,mul_sum,look_starts]
  rw [sum_comm]
  unfold sumStarts
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro q _
  ring

variable {M : Mat I} {z : ℝ} {R n : ℕ} {l : List I}

theorem reach_succ (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (n : ℕ) (F : List U → ℝ) :
    reach M z R l (n+1) F =
    single M z R l (fun p => reach M z R l n (fun q => F (p++q))) := by
  rw [reach,pack,via,sum_image]
  · rw [sum_product,single]
    apply sum_congr rfl
    intro a _
    rw [reach,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [law_join M z a p,List.append_assoc,List.singleton_append,mul_assoc]
  · intro u hu v hv eq
    have h := avoid_one (word_bound R l u.1 (mem_product.mp hu).1).2.2
    have g := avoid_one (word_bound R l v.1 (mem_product.mp hv).1).2.2
    obtain ⟨a,_,b⟩ := split_first (x:=plus) (y:=plus) h g (by simp) (by simp) eq
    exact Prod.ext a b

theorem reach_flip (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (n : ℕ) (F : List U → ℝ) :
    reach M z R l (n+1) F =
    reach M z R l n (fun q => single M z R l (fun p => F (p++q))) := by
  rw [reach_succ]
  simp only [reach,single,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro a _
  ring

theorem reach_stable (root : test R l M z=1) {F : List U → ℝ} (pre : Pref n F) :
    reach M z R l (n+1) F = reach M z R l n F := by
  induction n generalizing F with
  | zero =>
    have e (v : List U) : F v=F [] := pre [] v (by simp)
    simp only [reach,e,←sum_mul,law_mass R _ root]
  | succ n ih =>
    rw [reach_succ,reach_succ M z R l n]
    apply sum_congr rfl
    intro a _
    congr 1
    apply ih
    intro p q hp
    dsimp only
    rw [←List.append_assoc,pre]
    simp only [List.length_append,List.length_singleton]
    omega

theorem raw_stable (root : test R l M z=1) {F : List U → ℝ} (pre : Pref (n+1) F) :
    raw M z R l (n+1) F = raw M z R l n F := by
  apply reach_stable root
  intro p q hp
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [look_pref pre _ p q hp]

#print axioms raw_starts
#print axioms reach_succ
#print axioms reach_stable
#print axioms raw_stable
end Bridge154
