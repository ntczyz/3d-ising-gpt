import Mathlib.Data.Real.Basic

namespace Butterfly131

-- The first Boolean is the least-significant bit of the slice.
def State : Nat → Type
  | 0 => Unit
  | n+1 => Bool × State n

def ham : (n : Nat) → State n → State n → Nat
  | 0,_,_ => 0
  | n+1,(s,u),(t,v) => ham n u v + (if s=t then 0 else 1)

def total {R : Type} [Add R] : (n : Nat) → (State n → R) → R
  | 0,f => f ()
  | n+1,f => total n (fun t => f (false,t)) + total n (fun t => f (true,t))

-- A full binary tree stores one coefficient at each slice configuration.
inductive Layer (R : Type) : Nat → Type
  | leaf : R → Layer R 0
  | node {n : Nat} : Layer R n → Layer R n → Layer R (n+1)

def atState {R} : {n : Nat} → Layer R n → State n → R
  | _,.leaf x,_ => x
  | _,.node l r,(s,t) => atState (if s then r else l) t

def tabulate {R} : (n : Nat) → (State n → R) → Layer R n
  | 0,f => .leaf (f ())
  | n+1,f => .node (tabulate n (fun t => f (false,t))) (tabulate n (fun t => f (true,t)))

@[simp] theorem read_table {R} (n : Nat) (f : State n → R) (s : State n) :
    atState (tabulate n f) s=f s := by
  induction n with
  | zero => cases s; rfl
  | succ n ih => rcases s with ⟨s,t⟩; cases s <;> simp [tabulate,atState,ih]

def zip {R} (op : R → R → R) : {n : Nat} → Layer R n → Layer R n → Layer R n
  | _,.leaf x,.leaf y => .leaf (op x y)
  | _,.node a b,.node c d => .node (zip op a c) (zip op b d)

@[simp] theorem read_zip {R} (op : R → R → R) {n} (f g : Layer R n) (s : State n) :
    atState (zip op f g) s=op (atState f s) (atState g s) := by
  induction f with
  | leaf x => cases g; rfl
  | node a b ia ib => cases g with
    | node c d => rcases s with ⟨s,t⟩; cases s <;> simp [zip,atState,ia,ib]

variable {R : Type} [CommSemiring R]

theorem total_scale (n : Nat) (a : R) (f : State n → R) :
    total n (fun t => a*f t)=a*total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih,mul_add]

-- The recursive calls are shared by both output branches.
def heat (z : R) : {n : Nat} → Layer R n → Layer R n
  | _,.leaf x => .leaf x
  | _,.node a b =>
    let l := heat z a
    let r := heat z b
    .node (zip (fun x y => x+z*y) l r) (zip (fun x y => x+z*y) r l)

theorem butterfly (z : R) {n} (f : Layer R n) (s : State n) :
    atState (heat z f) s=total n (fun t => z^(ham n s t)*atState f t) := by
  induction f with
  | leaf x => simp [heat,atState,total,ham]
  | node l r il ir =>
    rcases s with ⟨s,u⟩
    have shift (k : Nat) (v : R) : z^(k+1)*v=z*(z^k*v) := by
      rw [pow_succ,mul_right_comm,mul_comm]
    cases s <;>
      simp [heat,atState,total,ham,il,ir,shift,total_scale,add_comm]

-- A direct spin summation for a prescribed last slice. Each internal vertical
-- edge is counted by ham, each slice contributes row, and cap is one end face.
def fixedEnd (z : R) (row cap : State n → Nat) : Nat → State n → R
  | 0,s => z^(row s+cap s)
  | h+1,s => z^(row s)*total n (fun t => z^(ham n s t)*fixedEnd z row cap h t)

def advance (z : R) (row cap : State n → Nat) : Nat → Layer R n
  | 0 => tabulate n fun s => z^(row s+cap s)
  | h+1 => zip (·*·) (tabulate n fun s => z^(row s)) (heat z (advance z row cap h))

theorem slice_transfer (z : R) (row cap : State n → Nat) (h : Nat) (s : State n) :
    atState (advance z row cap h) s=fixedEnd z row cap h s := by
  induction h generalizing s with
  | zero => simp [advance,fixedEnd]
  | succ h ih => simp [advance,fixedEnd,butterfly,ih]

-- The linear packed index has y as its slow coordinate and z as its fast one.
def number : (n : Nat) → State n → Nat
  | 0,_ => 0
  | n+1,(s,t) => s.toNat+2*number n t

def bits (x : Nat) : (n : Nat) → State n
  | 0 => ()
  | n+1 => (x.testBit 0,bits (x/2) n)

-- Each transverse bond is counted once at its smaller coordinate. Both
-- exterior faces count when a dimension is one, as these are distinct bonds.
def capCost (n s : Nat) := ((List.range n).filter s.testBit).length
def rowCost (b c s : Nat) : Nat := Id.run do
  let mut d := 0
  for y in [:b] do
    for z in [:c] do
      let i := y*c+z
      let bit := s.testBit i
      if y+1<b && bit != s.testBit (i+c) then d := d+1
      if z+1<c && bit != s.testBit (i+1) then d := d+1
      if bit then
        d := d + (if y=0 then 1 else 0) + (if y+1=b then 1 else 0)
          + (if z=0 then 1 else 0) + (if z+1=c then 1 else 0)
  return d

def partition (z : R) (h b c : Nat) :=
  let row := fun s => rowCost b c (number (b*c) s)
  let cap := fun s => capCost (b*c) (number (b*c) s)
  let f := advance z row cap h
  total (b*c) fun s => z^(cap s)*atState f s

theorem partition_direct (z : R) (h b c : Nat) :
    partition z h b c=total (b*c) (fun s =>
     z^(capCost (b*c) (number (b*c) s))*fixedEnd z
     (fun u => rowCost b c (number (b*c) u)) (fun u => capCost (b*c) (number (b*c) u)) h s) := by
  simp [partition,slice_transfer]

end Butterfly131
