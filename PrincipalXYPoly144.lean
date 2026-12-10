import Mathlib.Tactic.Ring
namespace PrincipalXYPoly144
structure Mon where
  i : ℕ
  j : ℕ
  c : ℤ
  deriving DecidableEq, BEq, Inhabited

inductive Expr where
| x | r | c (v : ℤ) | stored (coefficients : List Mon) | add (p q : Expr) | mul (p q : Expr) | neg (p : Expr) | pow (p : Expr) (n : ℕ)
instance : OfNat Expr n := ⟨Expr.c n⟩
instance : Add Expr := ⟨Expr.add⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun a b => Expr.add a (Expr.neg b)⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Pow Expr ℕ := ⟨Expr.pow⟩

def merge : ℕ → List Mon → List Mon → List Mon
  | 0, a,b => a++b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, a::xs, b::ys =>
    if a.i=b.i ∧ a.j=b.j then ⟨a.i,a.j,a.c+b.c⟩ :: merge n xs ys
    else if a.i<b.i ∨ (a.i=b.i ∧ a.j<b.j) then a::merge n xs (b::ys)
    else b::merge n (a::xs) ys
def plus (a b : List Mon) := merge (a.length+b.length) a b
def multiply (a b : Mon) : Mon := ⟨a.i+b.i,a.j+b.j,a.c*b.c⟩
def times : List Mon → List Mon → List Mon
  | [], _ => []
  | a::q,w => plus (w.map (multiply a)) (times q w)
def pwr (v : List Mon) : ℕ → List Mon
  | 0 => [⟨0,0,1⟩]
  | n+1 => times (pwr v n) v
def compile : Expr → List Mon
  | .x => [⟨1,0,1⟩] | .r => [⟨0,1,1⟩] | .c z => [⟨0,0,z⟩]
  | .stored xs => xs
  | .add a b => plus (compile a) (compile b)
  | .mul a b => times (compile a) (compile b)
  | .neg a => (compile a).map (fun m => {m with c := -m.c})
  | .pow a n => pwr (compile a) n
def compact (v : Expr) := (compile v).filter (fun m => m.c != 0)

section
variable {F : Type*} [CommRing F] (x r : F)
def term (a : Mon) := (a.c:F)*x^a.i*r^a.j
def listValue : List Mon → F
  | [] => 0 | a::q => term x r a+listValue q
def val : Expr → F
  | .x => x | .r => r | .c z => z
  | .stored xs => listValue x r xs
  | .add a b => val a + val b
  | .mul a b => val a * val b
  | .neg a => -val a
  | .pow a n => val a ^ n

theorem append_ok (a b : List Mon) :
    listValue x r (a++b)=listValue x r a+listValue x r b := by
  induction a with
  | nil => simp [listValue]
  | cons a q ih => simp [listValue,ih,add_assoc]

theorem merge_ok (n : ℕ) (u v : List Mon) :
    listValue x r (merge n u v) = listValue x r u+listValue x r v := by
  induction n generalizing u v with
  | zero => exact append_ok x r u v
  | succ n ih =>
    cases u with
    | nil => simp [merge,listValue]
    | cons a xs =>
      cases v with
      | nil => simp [merge,listValue]
      | cons b ys =>
        unfold merge
        split
        · next h =>
            rcases h with ⟨hi,hj⟩
            simp only [listValue,ih,term,Int.cast_add,hi,hj]; ring
        · split <;> simp only [listValue,ih] <;> ring

theorem plus_ok (a b : List Mon) :
    listValue x r (plus a b) = listValue x r a+listValue x r b :=
  merge_ok x r _ a b

theorem scaled_ok (a : Mon) (w : List Mon) :
    listValue x r (w.map (multiply a))=term x r a*listValue x r w := by
  induction w with
  | nil => simp [listValue]
  | cons b bs ih =>
    simp only [List.map_cons,listValue,ih,multiply,term,Int.cast_mul,pow_add]; ring

theorem times_ok (a b : List Mon) :
    listValue x r (times a b)=listValue x r a*listValue x r b := by
  induction a with
  | nil => simp [times,listValue]
  | cons a q ih => rw [times,plus_ok,scaled_ok,ih,listValue]; ring

theorem neg_ok (w : List Mon) :
    listValue x r (w.map (fun m => {m with c := -m.c})) = -listValue x r w := by
  induction w with
  | nil => simp [listValue]
  | cons a q ih => simp only [List.map_cons,listValue,ih,term,Int.cast_neg]; ring

theorem pwr_ok (w : List Mon) (n : ℕ) :
    listValue x r (pwr w n) = (listValue x r w)^n := by
  induction n with
  | zero => simp [pwr,listValue,term]
  | succ n ih => rw [pwr,times_ok,ih,pow_succ]

theorem compile_ok (v : Expr) : listValue x r (compile v)=val x r v := by
  induction v with
  | x | r | c => simp [compile,listValue,term,val]
  | stored xs => rfl
  | add a b ia ib => rw [compile,plus_ok,ia,ib,val]
  | mul a b ia ib => rw [compile,times_ok,ia,ib,val]
  | neg a ia => rw [compile,neg_ok,ia,val]
  | pow a n ia => rw [compile,pwr_ok,ia,val]

theorem filter_ok (w : List Mon) : listValue x r (w.filter (fun m => m.c != 0))=listValue x r w := by
  induction w with
  | nil => rfl
  | cons a q ih =>
    by_cases h : a.c=0
    · simp [h,listValue,term,ih]
    · simp [h,listValue,ih]

theorem certified (p q : Expr) (h : compact p = compact q) : val x r p=val x r q := by
  have e := congrArg (listValue x r) h
  simpa only [compact,filter_ok,compile_ok] using e
end
#print axioms certified
end PrincipalXYPoly144
