import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Prod

/-! The one-site bit pair is (s,f). The two global bits are parity
    of S and the binary quadratic form on spin and flip labels.
    A silent state has empty S and a constant f. -/
namespace Orbit149
abbrev Bits := Bool × Bool
def sum (x y : Bits) : Bits := (xor x.1 y.1,xor x.2 y.2)
def code (black : Bool) (d : Bits) : Bits := (d.1, if d.1 then black else d.2)
def joining (u : Option Bool) (d : Bits) : Option Bool :=
  if d.1 then none else if u=some d.2 then some d.2 else none

structure Net (X : Type) where
  grade : X → Bits
  quiet : X → Option Bool
  edge : X → X → Prop

structure Port (X : Type) where
  black : Bool
  flag : X → Bool
  toggle : X → X

variable {X : Type}
structure Valid (N : Net X) : Prop where
  label : ∀ x y, N.edge x y → N.grade x = N.grade y
  dead : ∀ x y, N.edge x y → N.quiet x = N.quiet y

structure Fits (N : Net X) (p : Port X) : Prop where
  change : ∀ x, N.grade (p.toggle x) =
      sum (N.grade x) (true,xor (p.flag x) p.black)
  same : ∀ x, p.flag (p.toggle x) = p.flag x
  exit : ∀ x f, N.quiet x = some f →
      p.flag x=f ∧ N.quiet (p.toggle x)=none
  room : ∀ g f, ∃ x, N.grade x = g ∧ N.quiet x=none ∧ p.flag x=f ∧
      N.quiet (p.toggle x)=none

inductive Can (N : Net X) : X → X → Prop
  | refl (x : X) : Can N x x
  | step {x y} (e : N.edge x y) : Can N x y
  | symm {x y} (h : Can N x y) : Can N y x
  | trans {x y z} (h : Can N x y) (k : Can N y z) : Can N x z

def Full (N : Net X) : Prop := ∀ x y, N.quiet x=none → N.quiet y=none →
    N.grade x=N.grade y → Can N x y

theorem preserved {N : Net X} (v : Valid N) {x y} (h : Can N x y) :
    N.grade x=N.grade y ∧ N.quiet x=N.quiet y := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | step e => exact ⟨v.label _ _ e,v.dead _ _ e⟩
  | symm _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ a b => exact ⟨a.1.trans b.1,a.2.trans b.2⟩

inductive Move (N : Net X) (p : Port X) : X × Bits → X × Bits → Prop
  | old {x y} (d : Bits) (e : N.edge x y) : Move N p (x,d) (y,d)
  | site (x : X) (f : Bool) : Move N p (x,true,f) (x,true,!f)
  | bridge (x : X) (s f : Bool) (k : p.flag x ≠ f) :
      Move N p (x,s,f) (p.toggle x,!s,f)

def grow (N : Net X) (p : Port X) : Net (X × Bits) :=
  ⟨fun z => sum (N.grade z.1) (code (!p.black) z.2),
   fun z => joining (N.quiet z.1) z.2, Move N p⟩

def lift (a : Port X) : Port (X × Bits) :=
  ⟨a.black,fun z => a.flag z.1,fun z => (a.toggle z.1,z.2)⟩
def last (p : Port X) : Port (X × Bits) :=
  ⟨!p.black,fun z => z.2.2,fun z => (z.1,!z.2.1,z.2.2)⟩

theorem join_silent (d : Bits) (u : Option Bool) (f : Bool) :
    joining u d = some f ↔ u=some f ∧ d=(false,f) := by
  rcases d with ⟨s,c⟩
  cases s <;> cases c <;> cases f <;> cases u with
  | none => decide
  | some r => cases r <;> decide

theorem active (d : Bits) : joining none d = none := by
  cases d with | mk x y => cases x <;> cases y <;> rfl

theorem inverse_code (g d : Bits) : sum (sum g d) d = g := by
  rcases g with ⟨a,b⟩
  rcases d with ⟨c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> rfl

theorem triple (a b c : Bits) : sum (sum a b) c = sum (sum a c) b := by
  revert a b c
  decide

theorem one_bit (x f s : Bool) : code x (!s,f) =
    sum (code x (s,f)) (true,xor f x) := by
  cases x <;> cases f <;> cases s <;> rfl

variable {N : Net X} {p : Port X}

theorem live_cross (h : Fits N p) (x : X) (s f : Bool) (k : p.flag x ≠ f) :
    joining (N.quiet x) (s,f) = none := by
  cases he : joining (N.quiet x) (s,f) with
  | none => rfl
  | some j =>
    obtain ⟨e,a⟩ := (join_silent _ _ _).mp he
    have eq : f=j := congrArg Prod.snd a
    exact False.elim (k ((h.exit x j e).1.trans eq.symm))

theorem bridge_bits : ∀ (g : Bits) (c a s f : Bool), a ≠ f →
    sum g (code (!c) (s,f)) =
      sum (sum g (true,xor a c)) (code (!c) (!s,f)) := by decide

theorem valid_grow (v : Valid N) (h : Fits N p) : Valid (grow N p) := by
  constructor
  · intro x y e
    change Move N p x y at e
    cases e with
    | old d a => simp only [grow,v.label _ _ a]
    | site => rfl
    | bridge x s f k =>
      simp only [grow,h.change]
      exact bridge_bits _ _ _ _ _ k
  · intro x y e
    change Move N p x y at e
    cases e with
    | old d a => simp only [grow,v.dead _ _ a]
    | site => rfl
    | bridge x s f k =>
      have k' : p.flag (p.toggle x) ≠ f := by rw [h.same]; exact k
      exact (live_cross h x s f k).trans (live_cross h _ (!s) f k').symm

theorem lift_fits (p : Port X) {a : Port X} (h : Fits N a) :
    Fits (grow N p) (lift a) := by
  constructor
  · rintro ⟨y,d⟩
    simp only [lift,grow,h.change]
    exact triple _ _ _
  · rintro ⟨y,_⟩
    exact h.same y
  · rintro ⟨y,d⟩ f e
    obtain ⟨k,_⟩ := (join_silent d (N.quiet y) f).mp e
    refine ⟨(h.exit y f k).1,?_⟩
    simp only [grow,lift,(h.exit y f k).2,active]
  · intro g f
    let d : Bits := (false,false)
    obtain ⟨y,y₁,y₂,y₃,y₄⟩ := h.room (sum g (code (!p.black) d)) f
    exact ⟨(y,d),by simp only [grow,lift,y₁,y₂,y₃,y₄,active,inverse_code,and_self]⟩

theorem last_fits (h : Fits N p) : Fits (grow N p) (last p) := by
  constructor
  · rintro ⟨y,s,f⟩
    simp only [last,grow,one_bit]
    have eq : ∀ g d k : Bits, sum g (sum d k)=sum (sum g d) k := by decide
    exact eq _ _ _
  · intro x; rfl
  · rintro ⟨y,d⟩ f e
    obtain ⟨_,rfl⟩ := (join_silent d (N.quiet y) f).mp e
    exact ⟨rfl,rfl⟩
  · intro g f
    let d : Bits := (false,f)
    obtain ⟨y,y₁,y₂,_⟩ := h.room (sum g (code (!p.black) d)) f
    refine ⟨(y,d),?_,?_,rfl,?_⟩ <;> simp only [grow,last,y₁,y₂,active,inverse_code]

theorem inside (p : Port X) {x y} (h : Can N x y) (d : Bits) :
    Can (grow N p) (x,d) (y,d) := by
  induction h with
  | refl => exact .refl _
  | step e => exact .step (.old d e)
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r

theorem switch (h : Fits N p) (u : Full N) (x : X) (hx : N.quiet x=none)
    (s f : Bool) : ∃ y, N.quiet y=none ∧ Can (grow N p) (x,s,f) (y,!s,f) := by
  obtain ⟨k,k₁,k₂,k₃,k₄⟩ := h.room (N.grade x) (!f)
  have going := inside p (u x k hx k₂ k₁.symm) (s,f)
  have diff : p.flag k ≠ f := by rw [k₃]; cases f <;> decide
  exact ⟨p.toggle k,k₄,.trans going (.step (.bridge k s f diff))⟩

theorem reset_live (h : Fits N p) (u : Full N) (x : X)
    (hx : N.quiet x=none) (d : Bits) :
    ∃ y, N.quiet y=none ∧ Can (grow N p) (x,d) (y,false,false) := by
  have pull (x' : X) (hx' : N.quiet x'=none) :
     ∃ y, N.quiet y=none ∧ Can (grow N p) (x',true,true) (y,false,false) := by
    obtain ⟨y,hy,c⟩ := switch h u x' hx' true false
    exact ⟨y,hy,.trans (.step (.site x' true)) c⟩
  rcases d with ⟨s,f⟩
  cases s <;> cases f
  · exact ⟨x,hx,.refl _⟩
  · obtain ⟨k,hk,c⟩ := switch h u x hx false true
    obtain ⟨y,hy,c'⟩ := pull k hk
    exact ⟨y,hy,.trans c c'⟩
  · exact switch h u x hx true false
  · exact pull x hx

theorem reset (h : Fits N p) (u : Full N) (x : X) (s f : Bool)
    (live : joining (N.quiet x) (s,f)=none) :
    ∃ y, N.quiet y=none ∧ Can (grow N p) (x,s,f) (y,false,false) := by
  cases e : N.quiet x with
  | none => exact reset_live h u x e _
  | some j =>
    obtain ⟨ef,ht⟩ := h.exit x j e
    by_cases k : p.flag x = f
    · have ss : s=true := by
        by_cases a : s=true
        · exact a
        · have dead : joining (N.quiet x) (s,f) = some j := by
            apply (join_silent _ _ _).mpr
            exact ⟨e,Prod.ext (by simp [a]) (k.symm.trans ef)⟩
          rw [dead] at live
          contradiction
      subst s
      have diff : p.flag x ≠ !f := by rw [k]; cases f <;> decide
      obtain ⟨y,hy,c⟩ := reset_live h u _ ht (false,!f)
      exact ⟨y,hy,.trans (.step (.site x f)) (.trans (.step (.bridge x true (!f) diff)) c)⟩
    · obtain ⟨y,hy,c⟩ := reset_live h u _ ht (!s,f)
      exact ⟨y,hy,.trans (.step (.bridge x s f k)) c⟩

theorem full_grow (v : Valid N) (h : Fits N p) (u : Full N) : Full (grow N p) := by
  rintro ⟨x,s,f⟩ ⟨y,t,g⟩ hx hy eq
  obtain ⟨x',hx',a⟩ := reset h u _ _ _ hx
  obtain ⟨y',hy',b⟩ := reset h u _ _ _ hy
  have z := ((preserved (valid_grow v h) a).1.symm.trans eq).trans
     (preserved (valid_grow v h) b).1
  have zz : N.grade x'=N.grade y' := by
    have e := congrArg (fun k => sum k (code (!p.black) (false,false))) z
    simpa only [grow,inverse_code] using e
  exact .trans a (.trans (inside p (u _ _ hx' hy' zz) _) (.symm b))

#print axioms valid_grow
#print axioms full_grow
#print axioms lift_fits
#print axioms last_fits
end Orbit149
