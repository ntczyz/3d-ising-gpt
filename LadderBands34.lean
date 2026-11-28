import Bands34
namespace LadderBands34
-- A mask is the set of rows (top bit 0, bottom bit 1) occupied across the cut.
-- The pair (red,blue) is coded as red + 4*blue.
def legal (r u v : Nat) := r &&& u == 0 && (r ||| u) &&& v == 0
def events (i : Nat) := (List.range 16).bind (fun j => ([0,3] : List Nat).bind
  (fun v => ([0,3] : List Nat).filterMap (fun w =>
    let r:=i%4
    let b:=i/4
    let u:=j%4
    let d:=j/4
    if legal r u v && legal b d w && ((r ||| u ||| v)==(b ||| d ||| w)) then
      some (j,((u%2)+(u/2)+(if v=3 then 1 else 0)))
    else none)))
def category (j : Nat) : Option (Nat × Nat) :=
  if j=0 then some (0,0) else if j=3 ∨ j=5 ∨ j=10 then some (1,0)
  else if j=12 then some (1,1) else if j=15 then some (2,0) else none
def signature (l : List (Nat × Nat)) := l.filterMap (fun p =>
  (category p.1).map (fun c => (c.1,p.2+c.2)))
def predicted (i : Nat) : List (Nat × Nat) :=
  if i=0 then [(0,0),(0,1),(1,2),(1,1),(1,1),(1,2),(2,2)]
  else if i=3 ∨ i=5 ∨ i=10 then [(0,0),(1,1)]
  else if i=12 then [(0,1),(1,2)] else if i=15 then [(0,0)] else []
theorem enumerate : ∀ i : Fin 16, signature (events i)=predicted i := by native_decide
structure Three where
  a : ℝ
  b : ℝ
  c : ℝ
def val (v : Three) (i : Nat) := if i=0 then v.a else if i=1 then v.b else v.c
def pack (x : ℝ) (v : Three) (j : Nat) := match category j with
  | none => 0
  | some (i,k) => x^k*val v i
def eval (x : ℝ) (w : Nat → ℝ) (l : List (Nat × Nat)) :=
  (l.map (fun p => x^p.2*w p.1)).sum
theorem collect (x : ℝ) (v : Three) (l : List (Nat × Nat)) :
    eval x (pack x v) l=eval x (val v) (signature l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨j,k⟩
    cases h : category j with
    | none => simpa [eval,pack,signature,h] using ih
    | some c =>
      rcases c with ⟨i,d⟩
      simpa [eval,pack,signature,h,pow_add,mul_assoc] using congrArg
        (fun z : ℝ => x^k*(x^d*val v i)+z) ih
def advance (x : ℝ) (v : Three) : Three :=
  ⟨(1+x)*v.a+2*x*(1+x)*v.b+x^2*v.c,v.a+x*v.b,v.a⟩
theorem one_column (x : ℝ) (v : Three) (i : Fin 16) :
    eval x (pack x v) (events i)=pack x (advance x v) i := by
  rw [collect,enumerate]
  fin_cases i <;> simp [eval,predicted,pack,category,val,advance] <;> ring
def initial : Three := ⟨1,0,0⟩
def weights (x : ℝ) (w : ℕ) := ((advance x)^[w] initial).a
theorem recurrence (x : ℝ) (w : ℕ) :
    weights x (w+3)=(1+2*x)*weights x (w+2)+(x+2*x^2)*weights x (w+1)-x^3*weights x w := by
  simp only [weights,Function.iterate_succ_apply',advance]
  ring
theorem initial_cases (x : ℝ) : weights x 0=1 ∧ weights x 1=1+x ∧ weights x 2=1+4*x+4*x^2 := by
  simp [weights,Function.iterate_succ_apply',advance,initial]
  ring
def raw (x : ℝ) (f : Nat → ℝ) (i : Nat) := if i<16 then eval x f (events i) else 0
def emptyCut (i : Nat) : ℝ := if i=0 then 1 else 0
theorem propagated (x : ℝ) (w : Nat) :
    (raw x)^[w] emptyCut=pack x ((advance x)^[w] initial) := by
  induction w with
  | zero =>
    funext i
    by_cases h : i=0
    · subst i; simp [emptyCut,pack,category,val,initial]
    · simp only [Function.iterate_zero_apply,emptyCut,if_neg h,pack,category]
      split_ifs <;> simp [initial,val]
  | succ w ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext i
    by_cases hi : i<16
    · exact (if_pos hi).trans (one_column x _ ⟨i,hi⟩)
    · have h0 : i≠0 := by omega
      have h1 : ¬ (i=3 ∨ i=5 ∨ i=10) := by omega
      have h2 : i≠12 := by omega
      have h3 : i≠15 := by omega
      simp [raw,hi,pack,category,h0,h1,h2,h3]
theorem four_five (x : ℝ) :
    weights x 4=1+10*x+35*x^2+50*x^3+25*x^4 ∧
    weights x 5=1+13*x+64*x^2+148*x^3+160*x^4+64*x^5 := by
  simp [weights,Function.iterate_succ_apply',advance,initial]
  constructor <;> ring
end LadderBands34


