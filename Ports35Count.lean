import Ports35
namespace Ports35Count
open Ports35
def code (n : ℤ) (x : Col) : Bool × Bool :=
  if x.ori then let u := decide (n%2 = if x.kind then 1 else 0); (u,u)
  else (x.kind,!x.kind)
def decode (n : ℤ) (p : Bool × Bool) : Col :=
  if p.1==p.2 then ⟨if p.1 then decide (n%2=1) else decide (n%2=0), true⟩
  else ⟨p.1,false⟩
theorem decode_code (n : ℤ) (c : Col) : decode n (code n c)=c := by
  obtain ⟨a,b⟩ := c
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with h|h <;> cases a <;> cases b <;> simp [code,decode,h]
theorem retraction (n : ℤ) (p : Bool × Bool) : code n (decode n p)=p := by
  obtain ⟨a,b⟩ := p
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with h|h <;> cases a <;> cases b <;> simp [code,decode,h]
def value (b : Bool) : ℤ := if b then 1 else 0
def mass (p : Bool × Bool) := value p.1+value p.2
theorem displacement (n : ℤ) (c : Col) : act n c = n+mass (code n c)-1 := by
  obtain ⟨a,b⟩ := c
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with h|h <;> cases a <;> cases b <;> simp [act,step,code,value,mass,h] <;> omega
def encode (n : ℤ) : List Col → List (Bool × Bool)
  | [] => []
  | x::xs => code n x :: encode (act n x) xs
def unpack (n : ℤ) : List (Bool × Bool) → List Col
  | [] => []
  | x::xs => let c:=decode n x; c :: unpack (act n c) xs
theorem unpack_encode (n : ℤ) (s : List Col) : unpack n (encode n s)=s := by
  induction s generalizing n with
  | nil => rfl
  | cons x xs ih => simp [encode,unpack,decode_code,ih]
theorem encode_unpack (n : ℤ) (s : List (Bool × Bool)) : encode n (unpack n s)=s := by
  induction s generalizing n with
  | nil => rfl
  | cons x xs ih => simp [encode,unpack,retraction,ih]
theorem endpoint (n : ℤ) (s : List Col) :
    walk s n = n+((encode n s).map mass).sum-s.length := by
  induction s generalizing n with
  | nil => simp [walk,encode]
  | cons x xs ih =>
    change walk xs (act n x) = _
    rw [ih]
    simp only [encode,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    have h:=displacement n x
    omega
theorem unwalk (s : List Col) (n : ℤ) : walk s.reverse (walk s n)=n := by
  induction s generalizing n with
  | nil => rfl
  | cons c s ih =>
    change walk (c::s).reverse (walk s (act n c)) = n
    rw [List.reverse_cons]
    change List.foldl act (walk s (act n c)) (s.reverse ++ [c])=n
    rw [List.foldl_append]
    change act (walk s.reverse (walk s (act n c))) c=n
    rw [ih]
    obtain ⟨a,b⟩ := c
    cases b <;> simp [act,twice]
theorem walk_inj (s : List Col) : Function.Injective (walk s) := by
  intro i j h
  simpa only [unwalk] using congrArg (walk s.reverse) h
theorem even_pal (s : List Col) : walk (s++s.reverse) 0=0 := by
  exact (List.foldl_append ..).trans (unwalk s 0)
theorem odd_pal (s : List Col) (a : Col) : walk (s++[a]++s.reverse) 0=0 ↔ a.ori=false := by
  change (s++[a]++s.reverse).foldl act 0=0 ↔ _
  rw [List.foldl_append,List.foldl_append]
  change walk s.reverse (act (walk s 0) a)=0 ↔ _

  -- rewrite only the right endpoint by injectivity
  constructor
  · intro h
    have eq := walk_inj s.reverse (h.trans (unwalk s 0).symm)
    obtain ⟨k,m⟩ := a
    cases m
    · rfl
    · simp only [act,if_true,step] at eq
      cases k <;> simp only [Bool.false_eq_true,if_false,if_true] at eq <;> split at eq <;> omega
  · intro h
    simp [act,h,unwalk]
theorem one_step (n : ℤ) (c : Col) : act n c=n-1 ∨ act n c=n ∨ act n c=n+1 := by
  obtain ⟨a,m⟩ := c
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with h|h <;> cases m <;> cases a <;> simp [act,step,h]
theorem extension_bound (s : List Col) (n : ℤ) :
    n-s.length ≤ walk s n ∧ walk s n ≤ n+s.length := by
  induction s generalizing n with
  | nil => simp [walk]
  | cons a s ih =>
    change n-(a::s).length ≤ walk s (act n a) ∧ walk s (act n a) ≤ n+(a::s).length
    simp only [List.length_cons,Nat.cast_succ]
    rcases one_step n a with ha|ha|ha <;> have h:=ih (act n a) <;> omega
def forward (n : ℤ) (k : ℕ) : List Col :=
  match k with
  | 0 => []
  | k+1 => decode n (true,true) :: forward (n+1) k
theorem max_endpoint (n : ℤ) (k : ℕ) : walk (forward n k) n=n+k := by
  induction k generalizing n with
  | zero => simp [forward,walk]
  | succ k ih =>
    change walk (forward (n+1) k) (act n (decode n (true,true)))=_
    have eq:=displacement n (decode n (true,true))
    simp only [retraction,mass,value,if_true] at eq
    rw [show act n (decode n (true,true))=n+1 by omega,ih,Nat.cast_succ]
    omega
theorem forward_length (n : ℤ) (k : ℕ) : (forward n k).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [forward,ih]
-- For a taller column the one-spin change mixes different marked column types.
theorem taller_feedback (q : ℝ) (hq : 0<q) (hq' : q<1) (r : ℕ) :
    0 < q-q^(r+2) := by
  have h : q^(r+1)<1 := pow_lt_one (le_of_lt hq) hq' (Nat.succ_ne_zero r)
  rw [show r+2=(r+1)+1 by omega,pow_succ]
  exact sub_pos.mpr (by simpa using mul_lt_mul_of_pos_right h hq)
theorem labels_collapse {T : Type*} (f : List Bool → T)
    (mix : ∀ p s a b, f (p++a::s)=f (p++b::s)) (p x y : List Bool)
    (h : x.length=y.length) : f (p++x)=f (p++y) := by
  induction x generalizing p y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have eq : xs.length=ys.length := Nat.succ.inj h
      calc
        f (p++a::xs) = f (p++b::xs) := mix _ _ _ _
        _ = f (p++b::ys) := by simpa using ih (p++[b]) ys eq
end Ports35Count





