import Mathlib.Data.Real.Basic

namespace Curl130
structure Bonds (G : Type) where
  x : Nat → Nat → Nat → G
  y : Nat → Nat → Nat → G
  z : Nat → Nat → Nat → G

-- Only edges and complete plaquettes in [0,X]×[0,Y]×[0,Z] are constrained.
structure Flat {G S : Type} (step : G → S → S) (e : Bonds G) (X Y Z : Nat) : Prop where
  xy : ∀ x y z, x<X → y<Y → z≤Z → ∀ s,
    step (e.y (x+1) y z) (step (e.x x y z) s) =
    step (e.x x (y+1) z) (step (e.y x y z) s)
  xz : ∀ x y z, x<X → y≤Y → z<Z → ∀ s,
    step (e.z (x+1) y z) (step (e.x x y z) s) =
    step (e.x x y (z+1)) (step (e.z x y z) s)
  yz : ∀ x y z, x≤X → y<Y → z<Z → ∀ s,
    step (e.z x (y+1) z) (step (e.y x y z) s) =
    step (e.y x y (z+1)) (step (e.z x y z) s)

structure Realizes {G S : Type} (step : G → S → S) (e : Bonds G) (X Y Z : Nat)
    (p : Nat → Nat → Nat → S) : Prop where
  x : ∀ x y z, x<X → y≤Y → z≤Z → p (x+1) y z=step (e.x x y z) (p x y z)
  y : ∀ x y z, x≤X → y<Y → z≤Z → p x (y+1) z=step (e.y x y z) (p x y z)
  z : ∀ x y z, x≤X → y≤Y → z<Z → p x y (z+1)=step (e.z x y z) (p x y z)

def walk {G S : Type} (step : G → S → S) (path : Nat → G) (s : S) : Nat → S
  | 0 => s
  | n+1 => step (path n) (walk step path s n)
def pot {G S : Type} (step : G → S → S) (e : Bonds G) (root : S) (x y z : Nat) : S :=
  walk step (e.z x y) (walk step (fun j => e.y x j 0) (walk step (fun i => e.x i 0 0) root x) y) z

theorem integrate {G S : Type} (step : G → S → S) (e : Bonds G) (X Y Z : Nat)
    (flat : Flat step e X Y Z) (s : S) : Realizes step e X Y Z (pot step e s) := by
  let p := pot step e s
  have hz (x y z : Nat) : p x y (z+1) = step (e.z x y z) (p x y z) := rfl
  have hy0 (x y : Nat) : p x (y+1) 0 = step (e.y x y 0) (p x y 0) := rfl
  have hx0 (x : Nat) : p (x+1) 0 0 = step (e.x x 0 0) (p x 0 0) := rfl
  have hy (x y z : Nat) (i : x≤X) (j : y<Y) (k : z≤Z) :
      p x (y+1) z=step (e.y x y z) (p x y z) := by
    induction z with
    | zero => exact hy0 x y
    | succ z ih =>
      rw [hz,hz,ih (by omega)]
      exact flat.yz x y z i j (by omega) _
  have hbase (x y : Nat) (i : x<X) (j : y≤Y) :
      p (x+1) y 0=step (e.x x y 0) (p x y 0) := by
    induction y with
    | zero => exact hx0 x
    | succ y ih =>
      rw [hy0,hy0,ih (by omega)]
      exact flat.xy x y 0 i (by omega) (by omega) _
  refine ⟨?_,hy,fun x y z _ _ _ => hz x y z⟩
  intro x y z i j k
  change p (x+1) y z=step _ (p x y z)
  induction z with
  | zero => exact hbase x y i j
  | succ z ih =>
    rw [hz,hz,ih (by omega)]
    exact flat.xz x y z i j (by omega) _

theorem recover {G S : Type} (step : G → S → S) (e : Bonds G) (X Y Z : Nat)
    (p : Nat → Nat → Nat → S) (f : Realizes step e X Y Z p)
    (x y z : Nat) (i : x≤X) (j : y≤Y) (k : z≤Z) :
    p x y z = pot step e (p 0 0 0) x y z := by
  have a : p x 0 0 = pot step e (p 0 0 0) x 0 0 := by
    induction x with
    | zero => rfl
    | succ x ih => rw [f.x x 0 0 (by omega) (by omega) (by omega),ih (by omega)]; rfl
  have b : p x y 0 = pot step e (p 0 0 0) x y 0 := by
    induction y with
    | zero => exact a
    | succ y ih => rw [f.y x y 0 i (by omega) (by omega),ih (by omega)]; rfl
  induction z with
  | zero => exact b
  | succ z ih => rw [f.z x y z i j (by omega),ih (by omega)]; rfl

def gradient (s : Nat → Nat → Nat → Bool) : Bonds Bool where
  x i j k := xor (s i j k) (s (i+1) j k)
  y i j k := xor (s i j k) (s i (j+1) k)
  z i j k := xor (s i j k) (s i j (k+1))

def plaquette (a b c d : Bool) := xor (xor a b) (xor c d)=false
structure EvenFaces (e : Bonds Bool) (X Y Z : Nat) : Prop where
  xy : ∀ x y z, x<X → y<Y → z≤Z → plaquette (e.x x y z) (e.y (x+1) y z) (e.y x y z) (e.x x (y+1) z)
  xz : ∀ x y z, x<X → y≤Y → z<Z → plaquette (e.x x y z) (e.z (x+1) y z) (e.z x y z) (e.x x y (z+1))
  yz : ∀ x y z, x≤X → y<Y → z<Z → plaquette (e.y x y z) (e.z x (y+1) z) (e.z x y z) (e.y x y (z+1))

theorem between (a b s : Bool) : s=xor a b ↔ xor s a=b := by
  cases a <;> cases b <;> cases s <;> decide
theorem parity_flat (a b c d : Bool) :
    plaquette a b c d ↔ ∀ s : Bool,xor b (xor a s)=xor d (xor c s) := by
  unfold plaquette
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem square_gradient (a b c d : Bool) :
    plaquette (xor a b) (xor b d) (xor a c) (xor c d) := by
  unfold plaquette
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem faces_iff (e : Bonds Bool) (X Y Z : Nat) :
    EvenFaces e X Y Z ↔ ∀ root : Bool,
    (pot xor e root 0 0 0=root ∧ Realizes xor e X Y Z (pot xor e root)) := by
  constructor
  · intro h root
    exact ⟨rfl,integrate xor e X Y Z
      ⟨fun x y z i j k => (parity_flat _ _ _ _).1 (h.xy x y z i j k),
       fun x y z i j k => (parity_flat _ _ _ _).1 (h.xz x y z i j k),
       fun x y z i j k => (parity_flat _ _ _ _).1 (h.yz x y z i j k)⟩ root⟩
  · intro h
    let p := pot xor e false
    have f : Realizes xor e X Y Z p := (h false).2
    have ex (x y z : Nat) (i : x<X) (j : y≤Y) (k : z≤Z) :
        e.x x y z = xor (p x y z) (p (x+1) y z) := (between _ _ _).2 (f.x x y z i j k).symm
    have ey (x y z : Nat) (i : x≤X) (j : y<Y) (k : z≤Z) :
        e.y x y z = xor (p x y z) (p x (y+1) z) := (between _ _ _).2 (f.y x y z i j k).symm
    have ez (x y z : Nat) (i : x≤X) (j : y≤Y) (k : z<Z) :
        e.z x y z = xor (p x y z) (p x y (z+1)) := (between _ _ _).2 (f.z x y z i j k).symm
    constructor
    · intro x y z i j k
      rw [ex x y z i (by omega) k,ey (x+1) y z (by omega) j k,ey x y z (by omega) j k,ex x (y+1) z i (by omega) k]
      exact square_gradient _ _ _ _
    · intro x y z i j k
      rw [ex x y z i j (by omega),ez (x+1) y z (by omega) j k,ez x y z (by omega) j k,ex x y (z+1) i j (by omega)]
      exact square_gradient _ _ _ _
    · intro x y z i j k
      rw [ey x y z i j (by omega),ez x (y+1) z i (by omega) k,ez x y z i (by omega) k,ey x y (z+1) i j (by omega)]
      exact square_gradient _ _ _ _

-- Every perimeter edge belongs to a boundary face. If it carries no
-- disagreement, the entire rectangular shell has the root spin.
structure Quiet (e : Bonds Bool) (X Y Z : Nat) : Prop where
  x : ∀ x y z, x<X → y≤Y → z≤Z → (y=0 ∨ y=Y ∨ z=0 ∨ z=Z) → e.x x y z=false
  y : ∀ x y z, x≤X → y<Y → z≤Z → (x=0 ∨ x=X ∨ z=0 ∨ z=Z) → e.y x y z=false
  z : ∀ x y z, x≤X → y≤Y → z<Z → (x=0 ∨ x=X ∨ y=0 ∨ y=Y) → e.z x y z=false

theorem shell_constant (e : Bonds Bool) (X Y Z : Nat) (p : Nat → Nat → Nat → Bool)
    (f : Realizes xor e X Y Z p) (q : Quiet e X Y Z)
    (x y z : Nat) (i : x≤X) (j : y≤Y) (k : z≤Z)
    (boundary : x=0 ∨ x=X ∨ y=0 ∨ y=Y ∨ z=0 ∨ z=Z) : p x y z=p 0 0 0 := by
  have vert (a b d : Nat) (ha : a≤X) (hb : b≤Y) (hd : d≤Z)
      (h : a=0 ∨ a=X ∨ b=0 ∨ b=Y) : p a b d=p a b 0 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [f.z _ _ _ ha hb (by omega),q.z _ _ _ ha hb (by omega) h]; simpa using ih (by omega)
  have face (a b d : Nat) (ha : a≤X) (hb : b≤Y) (hd : d≤Z) (h : d=0 ∨ d=Z) :
      p a b d=p 0 0 d := by
    have ax : p a 0 d=p 0 0 d := by
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [f.x _ _ _ (by omega) (by omega) hd,q.x _ _ _ (by omega) (by omega) hd (Or.inl rfl)]
        simpa using ih (by omega)
    induction b with
    | zero => exact ax
    | succ b ih =>
      rw [f.y _ _ _ ha (by omega) hd,q.y _ _ _ ha (by omega) hd (Or.inr (Or.inr h))]
      simpa using ih (by omega)
  rcases boundary with h|h|h|h|h
  · exact (vert x y z i j k (Or.inl h)).trans (face x y 0 i j (by omega) (Or.inl rfl))
  · exact (vert x y z i j k (Or.inr (Or.inl h))).trans (face x y 0 i j (by omega) (Or.inl rfl))
  · exact (vert x y z i j k (Or.inr (Or.inr (Or.inl h)))).trans (face x y 0 i j (by omega) (Or.inl rfl))
  · exact (vert x y z i j k (Or.inr (Or.inr (Or.inr h)))).trans (face x y 0 i j (by omega) (Or.inl rfl))
  · exact (face x y z i j k h).trans (vert 0 0 z (by omega) (by omega) k (Or.inl rfl))

end Curl130


