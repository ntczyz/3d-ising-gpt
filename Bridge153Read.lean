import Bridge153Words
import Restart151
open scoped Matrix BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J

def compressed (R : ℕ) (u : List I) (B : Mat I) (X : Mat J) (z : ℝ) : Mat J :=
  ∑ w ∈ words R u, (z^travel w * weight B plus plus w) • X^travel w

def plug (I : Type*) [Fintype I] [DecidableEq I] (X : Mat J) : Mat (I ⊕ J) :=
  glue (fun i j => if i=plus ∧ j=plus then X else 0)

theorem plug_entry (X : Mat J) (x y : Config (I ⊕ J)) :
    plug I X x y = if x ∘ Sum.inl=plus ∧ y ∘ Sum.inl=plus then
      X (x ∘ Sum.inr) (y ∘ Sum.inr) else 0 := by
  simp only [plug,glue]
  split <;> rfl

theorem plug_mul (X Y : Mat J) :
    plug I X * plug I Y = plug I (X*Y) := by
  rw [plug,plug,plug,glue_mul]
  apply congrArg (glue (I:=I) (J:=J))
  funext a b
  rw [sum_eq_single (plus (I:=I))]
  · by_cases e : a=plus <;> by_cases f : b=plus <;> simp [e,f]
  · intro j _ ne
    simp [ne]
  · simp

theorem plug_add (X Y : Mat J) :
    plug I X + plug I Y = plug I (X+Y) := by
  ext
  simp only [Matrix.add_apply,plug_entry]
  split <;> simp

theorem plug_right (X : Mat J) (p : W → Bool) :
    plug I X * gate (fun x => p (x ∘ Sum.inr)) = plug I (X * gate p) := by
  ext
  simp only [gate,Matrix.mul_diagonal,plug_entry]
  split <;> simp

theorem plug_left (X : Mat J) (p : W → Bool) :
    gate (fun x => p (x ∘ Sum.inr)) * plug I X = plug I (gate p * X) := by
  ext
  simp only [gate,Matrix.diagonal_mul,plug_entry]
  split <;> simp

theorem plug_visit (X : Mat J) (p : W → Bool) (R : ℕ) :
    visit (plug I X) (fun x => p (x ∘ Sum.inr)) R = plug I (visit X p R) := by
  induction R with
  | zero => ext; simp [visit,plug_entry]
  | succ n ih =>
    rw [Return150.step,Return150.step,ih,plug_right,show off
      (fun x : Config (I ⊕ J) => p (x ∘ Sum.inr)) =
      (fun x => off p (x ∘ Sum.inr)) from rfl,plug_right,plug_mul,plug_add]

theorem plug_cut (X : Mat J) (i : J) (R : ℕ) :
    Return150.cut (plug I X) (pin (Sum.inr i)) R = plug I (Return150.cut X (pin i) R) := by
  rw [Return150.cut,Return150.cut,show pin (Sum.inr i : I ⊕ J) =
      (fun x => pin i (x ∘ Sum.inr)) from rfl,plug_visit,plug_left]

theorem plug_suffix (R : ℕ) (X : Mat J) (w : List J) :
    process R (plug I X) (w.map Sum.inr) = plug I (process R X w) := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih => rw [List.map_cons,process,process,plug_cut,ih]

theorem series_restrict (R : ℕ) (u : List I) (all : ∀ i, i∈u)
    (B : Mat I) (X : Mat J) (z : ℝ) :
    glue (series (z • B) X (run R atom u)) = plug I (compressed R u B X z) := by
  unfold plug
  apply congrArg (glue (I:=I) (J:=J))
  funext i j
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    simp only [compressed,series,words,weight_scale]
  · rename_i h
    apply sum_eq_zero
    intro w hw
    obtain ⟨hi,hj,_⟩ := valid_run valid_atom R u i j w hw
    exact False.elim (h ⟨funext fun k => ((passed_iff ..).mp hi).2 k (all k),
      funext fun k => ((passed_iff ..).mp hj).2 k (all k)⟩)

theorem physical_start (t q z : ℝ) (hq : 0<q) (E : Finset (I × I)) (G : Finset (J × J)) :
    glue (series (z • T t q E) (T t q G) atom) = z • T t q (union E G) := by
  rw [series_atom]
  ext
  simp only [glue,Matrix.smul_apply,smul_eq_mul,tensor t q hq,mul_assoc]

theorem physical_prefix (R : ℕ) (u : List I) (all : ∀ i, i∈u) (t q z : ℝ) (hq : 0<q)
    (E : Finset (I × I)) (G : Finset (J × J)) :
    process R (z • T t q (union E G)) (u.map Sum.inl) =
      plug I (compressed R u (T t q E) (T t q G) z) := by
  rw [←physical_start t q z hq E G,←glue_run valid_atom,series_restrict R u all]

theorem physical_entry (R : ℕ) (u : List I) (all : ∀ i, i∈u) (t q z : ℝ) (hq : 0<q)
    (E : Finset (I × I)) (G : Finset (J × J)) (a b : W) :
    process R (z • T t q (union E G)) (u.map Sum.inl)
      (Sum.elim plus a) (Sum.elim plus b) =
      ∑ w ∈ words R u, (z^travel w * weight (T t q E) plus plus w) *
        (T t q G ^ travel w) a b := by
  rw [physical_prefix R u all _ _ _ hq,plug_entry,if_pos ⟨rfl,rfl⟩]
  simp only [compressed,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem readout (R : ℕ) (u : List I) (all : ∀ i, i∈u) (w : List J)
    (t q z : ℝ) (hq : 0<q) (E : Finset (I × I)) (G : Finset (J × J)) :
    test R (order u w) (T t q (union E G)) z =
      process R (compressed R u (T t q E) (T t q G) z) w plus plus := by
  rw [test,order,Restart151.process_append,physical_prefix R u all _ _ _ hq,
    plug_suffix,plug_entry,if_pos ⟨rfl,rfl⟩]
  rfl

#print axioms plug_suffix
#print axioms series_restrict
#print axioms physical_prefix
#print axioms physical_entry
#print axioms readout
end Bridge153
