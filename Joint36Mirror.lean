import Joint36
namespace Joint36Mirror
abbrev C := Bool × Bool × Bool
def dist (a b : Bool) : ℕ := if a=b then 0 else 1
def vert (a : C) := dist a.1 a.2.1 + dist a.2.1 a.2.2
def cross (a b : C) := dist a.1 b.1 + dist a.2.1 b.2.1 + dist a.2.2 b.2.2
def refl (e : Bool) (a : C) : C := (xor a.1 e,xor a.2.1 (!e),xor a.2.2 e)
theorem vert_const (e : Bool) (a : C) : vert a + vert (refl e a)=2 := by
  rcases a with ⟨i,j,k⟩; cases i <;> cases j <;> cases k <;> cases e <;> decide
theorem cross_const (e : Bool) (a b : C) : cross a b + cross (refl e a) (refl (!e) b)=3 := by
  rcases a with ⟨i,j,k⟩; rcases b with ⟨x,y,z⟩
  cases i <;> cases j <;> cases k <;> cases x <;> cases y <;> cases z <;> cases e <;> decide
theorem central (e : Bool) (a : C) : cross a (refl e a)=1+e.toNat := by
  rcases a with ⟨i,j,k⟩; cases i <;> cases j <;> cases k <;> cases e <;> decide

abbrev PairCol := C × C
-- List begins at the central adjacent pair, then adds the two outer columns.
def valid (e : Bool) : List PairCol → Prop
 | [] => True
 | p::t => p.2=refl e p.1 ∧ valid (!e) t
def outside (prior : PairCol) : List PairCol → ℕ
 | [] => 0
 | p::t => vert p.1+vert p.2+cross prior.1 p.1 + cross prior.2 p.2 + outside p t
def energy (p : PairCol) (t : List PairCol) :=
  cross p.1 p.2 + vert p.1 + vert p.2 + outside p t
theorem outside_count (e : Bool) (a : C) (t : List PairCol) (h : valid (!e) t) :
    outside (a,refl e a) t=5*t.length := by
  induction t generalizing a e with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨l,r⟩
    obtain ⟨hh,ht⟩:=h
    change r=refl (!e) l at hh
    subst r
    change vert l+vert (refl (!e) l)+cross a l+cross (refl e a) (refl (!e) l)+outside (l,refl (!e) l) ps=_
    rw [ih (!e) l ht,vert_const]
    have eq:=cross_const e a l
    simp only [List.length_cons]; omega

theorem physical_energy (e : Bool) (p : PairCol) (ps : List PairCol) (v : valid e (p::ps)) :
    energy p ps=5*ps.length+3+e.toNat := by
  rcases p with ⟨a,b⟩
  obtain ⟨hh,ht⟩:=v
  change b=refl e a at hh
  subst b
  unfold energy
  simp only [central, outside_count e a ps ht]
  have h:=vert_const e a
  omega

def sgn (b : Bool) : ℝ := if b then -1 else 1
def f (e a b : Bool) : ℝ := if b=xor a e then sgn a else 0
theorem homogeneous (e a b : Bool) : 2*f e a b = sgn a+sgn e*sgn b := by
  cases e <;> cases a <;> cases b <;> norm_num [f,sgn]
theorem one_mode (q : ℝ) (e a b : Bool) :
  q^(dist a false+dist b false)*f e false false + q^(dist a false+dist b true)*f e false true +
  q^(dist a true+dist b false)*f e true false + q^(dist a true+dist b true)*f e true true
      = (1-q^2)*f e a b := by
  cases e <;> cases a <;> cases b <;> norm_num [f,sgn,dist] <;> ring
theorem swap_f (e a b : Bool) : f e b a = sgn e*f e a b := by
  cases e <;> cases a <;> cases b <;> norm_num [f,sgn]
theorem opposite (e a b : Bool) : f e (!a) (!b) = -f e a b := by
  cases e <;> cases a <;> cases b <;> norm_num [f,sgn]
def triple (e : Bool) (p : PairCol) :=
  f e p.1.1 p.2.1*f (!e) p.1.2.1 p.2.2.1*f e p.1.2.2 p.2.2.2
def test (e : Bool) : List PairCol → ℝ
 | [] => 1
 | p::ps => triple e p*test (!e) ps
theorem triple_support (e : Bool) (p : PairCol) (h : triple e p≠0) : p.2=refl e p.1 := by
  rcases p with ⟨⟨a,b,c⟩,⟨x,y,z⟩⟩
  simp only [triple, f, ne_eq, mul_eq_zero, not_or] at h
  by_cases ha : x=xor a e <;> by_cases hb : y=xor b (!e) <;> by_cases hc : z=xor c e
  all_goals simp_all [refl]
theorem support (e : Bool) (s : List PairCol) (h : test e s≠0) : valid e s := by
  induction s generalizing e with
  | nil => trivial
  | cons p ps ih =>
    change triple e p * test (!e) ps ≠ 0 at h
    exact ⟨triple_support e p (left_ne_zero_of_mul h),ih _ (right_ne_zero_of_mul h)⟩
theorem transverse (q : ℝ) (e : Bool) (p : PairCol) (ps : List PairCol) :
   q^(energy p ps)*test e (p::ps)= q^(5*ps.length+3+e.toNat)*test e (p::ps) := by
  by_cases h : test e (p::ps)=0
  · simp [h]
  · rw [physical_energy e p ps (support e _ h)]

def columnSign (e : Bool) : ℝ := sgn e*sgn (!e)*sgn e
def swap (p : PairCol) : PairCol := (p.2,p.1)
theorem swap_triple (e : Bool) (p : PairCol) :
    triple e (swap p) = columnSign e * triple e p := by
  unfold triple swap columnSign
  simp only
  rw [swap_f e p.1.1 p.2.1,swap_f (!e) p.1.2.1 p.2.2.1,swap_f e p.1.2.2 p.2.2.2]
  ring

def labelSign (e : Bool) : ℕ → ℝ
 | 0 => 1
 | n+1 => columnSign e * labelSign (!e) n
termination_by n => n
theorem swap_sign (e : Bool) (s : List PairCol) :
  test e (s.map swap)=labelSign e s.length * test e s := by
  induction s generalizing e with
  | nil => simp [test,labelSign]
  | cons p ps ih => simp [test,labelSign,swap_triple,ih]; ring

theorem four (e : Bool) (n : ℕ) : labelSign e (n+4)=labelSign e n := by
  cases e <;> simp [labelSign,columnSign,sgn]
theorem plus (e : Bool) (a : ℕ) : labelSign e (4*a)=1 := by
  induction a with
  | zero => simp [labelSign]
  | succ a ih => rw [Nat.mul_succ,four,ih]
-- The real longitudinal kernel is an actual sum over the four input states of
-- each physical mirror pair. No assumption of a separated eigenbasis is needed.
abbrev P := Bool × Bool
def opts : List P := [(false,false),(false,true),(true,false),(true,true)]
def K (q : ℝ) (a b : P) := q^(dist a.1 b.1 + dist a.2 b.2)
def longSum (q : ℝ) : List P → (List P → ℝ) → ℝ
 | [],t => t []
 | a::s,t => (opts.map fun b => K q a b * longSum q s (fun z => t (b::z))).sum
def mode : List Bool → List P → ℝ
 | e::es,a::s => f e a.1 a.2*mode es s
 | _,_ => 1

theorem long_linear (q c : ℝ) (s : List P) (t : List P → ℝ) :
  longSum q s (fun z => c*t z)= c*longSum q s t := by
  induction s generalizing t with
  | nil => rfl
  | cons p ps ih =>
    simp only [longSum,opts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp_rw [ih]
    ring

theorem longitudinal (q : ℝ) (s : List P) (es : List Bool) (n : s.length=es.length) :
 longSum q s (mode es)=(1-q^2)^s.length *mode es s := by
  induction s generalizing es with
  | nil => simp [longSum]
  | cons a t ih =>
    cases es with
    | nil => simp at n
    | cons e es =>
      have h:=Nat.succ.inj n
      simp only [longSum,opts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mode]
      simp_rw [long_linear,ih es h]
      have eq:=one_mode q e a.1 a.2
      simp only [K,List.length_cons,pow_succ,mode]
      linear_combination (1-q^2)^t.length*mode es t*eq

theorem paired_product (q : ℝ) (a d : ℕ) :
  ((1-q^2)^d*q^a)*((1-q^2)^d*q^(a+1))
  = q^(2*a+1)*(1-q^2)^(2*d) := by
  rw [two_mul,two_mul,pow_add,pow_add,pow_add,pow_succ]; ring
def rowInv (a : C) : C := (a.2.2,a.2.1,a.1)
def flipC (a : C) : C := (!a.1,!a.2.1,!a.2.2)
def onBoth (g : C→C) (p : PairCol) : PairCol := (g p.1,g p.2)
theorem row_sym (e : Bool) (ps : List PairCol) :
  test e (ps.map (onBoth rowInv))=test e ps := by
  induction ps generalizing e with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons,test,triple,rowInv,onBoth,ih]; ring
theorem flip_sym (e : Bool) (ps : List PairCol) :
  test e (ps.map (onBoth flipC))=(-1)^ps.length*test e ps := by
  induction ps generalizing e with
  | nil => simp [test]
  | cons a t ih => simp [test,triple,flipC,onBoth,ih,opposite,pow_succ]; ring
def emptyC : C := (false,false,false)
def seed (e : Bool) := (emptyC,refl e emptyC)
def witness (e : Bool) : ℕ→List PairCol
  | 0 => []
  | n+1 => seed e::witness (!e) n
theorem nonzero (e : Bool) (n : ℕ) : test e (witness e n)=1 := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => cases e <;> simp [test,witness,seed,emptyC,f,sgn,triple,refl,ih]
theorem disjoint (e : Bool) (n : ℕ) : test (!e) (witness e (n+1))=0 := by
  cases e <;> simp [test,witness,seed,emptyC,f,sgn,triple,refl]end Joint36Mirror



