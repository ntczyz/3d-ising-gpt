import Mathlib.Data.Real.Basic
namespace CubeCut130

def ntrue : List Bool → Nat
  | [] => 0
  | b::w => (if b then 1 else 0)+ntrue w
def jumps : List Bool → Nat
  | [] => 0
  | [_] => 0
  | a::b::w => (if a=b then 0 else 1)+jumps (b::w)
def ham : List Bool → List Bool → Nat
  | x::s,y::t => (if x=y then 0 else 1)+ham s t
  | _,_ => 0
def sortWord (n k : Nat) := List.replicate k true ++ List.replicate (n-k) false

theorem left_ineq (x y : List Bool) (h : x.length=y.length) :
    ntrue x ≤ ntrue y + ham x y := by
  induction x generalizing y with
  | nil => simp [ntrue]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have H := ih y h
      cases a <;> cases b <;> simp [ntrue,ham] <;> omega

theorem zero_const (x : List Bool) (h : jumps x=0) : ntrue x=0 ∨ ntrue x=x.length := by
  have same (b : Bool) (w : List Bool) (z : jumps (b::w)=0) :
      ntrue (b::w) = if b then w.length+1 else 0 := by
    induction w generalizing b with
    | nil => cases b <;> simp [ntrue]
    | cons c w ih =>
      simp only [jumps,Nat.add_eq_zero] at z
      have eq : b=c := by by_contra bad; simp [bad] at z
      subst c
      have u := ih b z.2
      cases b <;> simp [ntrue] at * <;> omega
  cases x with
  | nil => simp [ntrue]
  | cons b w => have u:=same b w h; cases b <;> simp at * <;> omega

theorem mixed (w : List Bool) (k : 0<ntrue w) (l : ntrue w<w.length) : 1≤jumps w := by
  by_contra bad
  have z := zero_const w (by omega)
  omega

theorem sorted_jumps (n k : Nat) (h : k≤n) :
    jumps (sortWord n k) = if 0<k ∧ k<n then 1 else 0 := by
  have no (b : Bool) (v : Nat) : jumps (List.replicate v b)=0 := by
    induction v with
    | zero => rfl
    | succ v ih =>
      cases v with
      | zero => rfl
      | succ v => simpa [List.replicate_succ,jumps] using ih
  suffices jump : ∀ a b, jumps (List.replicate (a+1) true ++ List.replicate (b+1) false)=1 by
    by_cases hk : k=0
    · subst k; simp [sortWord,no]
    by_cases hn : n=k
    · subst n; simp [sortWord,no]
    obtain ⟨a,ha⟩:=Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨b,hb⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n-k≠0)
    rw [if_pos (show 0<k ∧ k<n by omega)]
    unfold sortWord
    rw [hb,ha]
    exact jump a b
  intro a b
  induction a with
  | zero => simpa [List.replicate_succ,jumps] using no false (b+1)
  | succ a ih => simpa [List.replicate_succ,jumps] using ih

theorem ham_symm (x y : List Bool) : ham x y=ham y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons b x ih => cases y with
    | nil => rfl
    | cons c y => simp [ham,ih x,ih y,eq_comm]

theorem zeros_ham (w : List Bool) (n : Nat) (h : w.length=n) :
    ham (List.replicate n false) w=ntrue w := by
  induction w generalizing n with
  | nil => subst n; rfl
  | cons b w ih =>
    subst n
    simp only [List.length_cons,List.replicate_succ,ham,ntrue]
    rw [ih _ rfl]
    cases b <;> simp

theorem sorted_count (n k : Nat) : ntrue (sortWord n k)=k := by
  have append (a b : List Bool) : ntrue (a++b)=ntrue a+ntrue b := by
    induction a with
    | nil => simp [ntrue]
    | cons x a ih => simp [ntrue,ih,Nat.add_assoc]
  have count (v : Bool) (m : Nat) : ntrue (List.replicate m v) = if v then m else 0 := by
    induction m with
    | zero => cases v <;> rfl
    | succ m ih => cases v <;> simp [List.replicate_succ,ntrue] at * <;> omega
  simp [sortWord,append,count]

theorem sorted_ham (n k l : Nat) (hk : k≤n) (hl : l≤n) :
    ham (sortWord n k) (sortWord n l) = (k-l)+(l-k) := by
  induction n generalizing k l with
  | zero =>
    have a : k=0 := by omega
    have b : l=0 := by omega
    subst k; subst l; rfl
  | succ n ih =>
    by_cases a : k=0
    · subst k
      have h := zeros_ham (sortWord (n+1) l) (n+1) (by simp [sortWord]; omega)
      rw [sorted_count] at h
      simpa [sortWord] using h
    by_cases b : l=0
    · subst l
      have h := zeros_ham (sortWord (n+1) k) (n+1) (by simp [sortWord]; omega)
      rw [sorted_count] at h
      rw [ham_symm]
      simpa [sortWord] using h
    obtain ⟨ka,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a
    obtain ⟨lb,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b
    simpa [sortWord,List.replicate_succ,ham] using ih ka lb (by omega) (by omega)

theorem compression_rows (x y : List Bool) (h : x.length=y.length) :
    (ntrue x-ntrue y)+(ntrue y-ntrue x) ≤ ham x y := by
  have a:=left_ineq x y h
  have b:=left_ineq y x h.symm
  rw [ham_symm y x] at b
  omega

end CubeCut130



