import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Checker127
open scoped BigOperators
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
abbrev Spin (I : Type) := I → Bool
def spin (b : Bool) : F := if b then -1 else 1
def flip (i : I) (s : Spin I) := Function.update s i (!(s i))
def color (c : I → Bool) (s : Spin I) : Spin I := fun i => if c i then !(s i) else s i
def parity (s : Spin I) : F := ∏ i, spin (s i)
def J (c : I → Bool) (f : Spin I → F) (s : Spin I) := parity s * f (color c s)

theorem twice (i : I) (s : Spin I) : flip i (flip i s)=s := by
  funext k
  by_cases h : k=i
  · subst k; simp [flip]
  · simp [flip,Function.update_noteq h]

theorem comm (i : I) (s : Spin I) (c : I → Bool) :
    flip i (color c s)=color c (flip i s) := by
  funext k
  by_cases h : k=i
  · subst k; cases hc : c i <;> simp [color,flip,hc]
  · simp [color,flip,Function.update_noteq h]

theorem parity_flip (i : I) (s : Spin I) : parity (flip i s) = -(parity s : F) := by
  unfold parity
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (fun j => spin (s j)) (Finset.mem_univ i)]
  have same : (∏ k ∈ Finset.univ.erase i, (spin (flip i s k) : F)) =
      ∏ k ∈ Finset.univ.erase i, spin (s k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [flip,Function.update_noteq (Finset.ne_of_mem_erase hk)]
  rw [same]
  cases h : s i <;> simp [flip,spin,h]

def W (i : I) (a b : F) (f : Spin I → F) (s : Spin I) := a*f s+b*f (flip i s)
theorem wire (i : I) (c : I → Bool) (a b : F) (f : Spin I → F) (s : Spin I) :
    W i a b (J c (W i a b f)) s = (a^2-b^2)*J c f s := by
  simp only [W,J,parity_flip,← comm,twice]
  ring

def weight (a : F) (u v : Bool) := if u=v then a else a⁻¹
def D (i j : I) (a : F) (f : Spin I → F) (s : Spin I) := weight a (s i) (s j)*f s

theorem edge (i j : I) (c : I → Bool) (hc : c i ≠ c j) (a : F) (ha : a ≠ 0)
    (f : Spin I → F) (s : Spin I) : D i j a (J c (D i j a f)) s = J c f s := by
  have localLaw (u v h k : Bool) (ne : h ≠ k) :
      weight a u v * weight a (if h then !u else u) (if k then !v else v) = 1 := by
    cases u <;> cases v <;> cases h <;> cases k <;> simp_all [weight]
  have h := localLaw (s i) (s j) (c i) (c j) hc
  change weight a (s i) (s j)*(parity s*(weight a (color c s i) (color c s j)*f (color c s))) = _
  calc
    _ = (weight a (s i) (s j)*weight a (color c s i) (color c s j))*(parity s*f (color c s)) := by ring
    _ = _ := by rw [show weight a (s i) (s j)*weight a (color c s i) (color c s j)=1 from h,one_mul]; rfl

-- A pair of words is traversed from the interface outward.
structure Gate (X : Type) (F : Type) where
  act : (X → F) → X → F
  scale : F

def sandwich {X} (middle : (X → F) → X → F) :
    List (Gate X F) → (X → F) → X → F
  | [], f => middle f
  | g::gs, f => g.act (sandwich middle gs (g.act f))

theorem cancel {X} (mid : (X → F) → X → F) (gs : List (Gate X F))
    (lin : ∀ g ∈ gs, ∀ k : F, ∀ f : X → F, g.act (fun s => k*f s) = fun s => k*g.act f s)
    (law : ∀ g ∈ gs, ∀ f, g.act (mid (g.act f)) = fun s => g.scale*mid f s)
    (f : X → F) (s : X) : sandwich mid gs f s = (gs.map Gate.scale).prod*mid f s := by
  induction gs generalizing f s with
  | nil => simp [sandwich]
  | cons g gs ih =>
    have h (f' : X → F) : sandwich mid gs f' = fun s => (gs.map Gate.scale).prod*mid f' s := by
      funext s'
      -- specialize induction after allowing the terminal coordinate to vary
      apply ih <;> aesop
    simp only [sandwich,h,lin g (by simp),law g (by simp),List.map_cons,List.prod_cons]
    ring
-- Parameterize the gate word by the actual open-box sweep.
inductive Brick (I F : Type) [Zero F] (c : I → Bool)
  | wire (i : I) (a : F)
  | bond (i j : I) (a : F) (nonzero : a ≠ 0) (opposite : c i ≠ c j)

def toGate {c : I → Bool} : Brick I F c → Gate (Spin I) F
  | .wire i a => ⟨W i a a⁻¹,a^2-(a⁻¹)^2⟩
  | .bond i j a _ _ => ⟨D i j a,1⟩

theorem physical_cancel (c : I → Bool) (bs : List (Brick I F c)) (f : Spin I → F) (s : Spin I) :
    sandwich (J c) (bs.map toGate) f s =
      ((bs.map toGate).map Gate.scale).prod * J c f s := by
  apply cancel
  · intro g hg k h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
    cases b <;> funext t <;> simp [toGate,W,D] <;> ring
  · intro g hg h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
    cases b with
    | wire i a => funext t; exact wire i c a a⁻¹ h t
    | bond i j a ha hc => funext t; simpa [toGate] using edge i j c hc a ha h t

def checker {m l : Nat} (p : Fin m × Fin l) : Bool := decide ((p.1.val+p.2.val)%2=1)
theorem opposite {m l : Nat} (p q : Fin m × Fin l)
    (h : q.1.val+q.2.val=p.1.val+p.2.val+1) : checker p ≠ checker q := by
  unfold checker
  intro eqn
  by_cases h1 : (p.1.val+p.2.val)%2=1
  · have h2 : (q.1.val+q.2.val)%2=1 := by simpa [h1] using eqn.symm
    omega
  · have h2 : (q.1.val+q.2.val)%2≠1 := by simpa [h1] using eqn.symm
    omega

abbrev BoxBrick (m l : Nat) (F : Type) [Zero F] := Brick (Fin m × Fin l) F checker
def along {m l : Nat} (i : Fin m) (y : Fin l) (a : F) (ha : a ≠ 0) : List (BoxBrick m l F) :=
  if h : y.val+1<l then
    [.bond (i,y) (i,⟨y.val+1,h⟩) a ha (opposite _ _ (by simp; omega))]
  else []
def across {m l : Nat} (i : Fin m) (y : Fin l) (a : F) (ha : a ≠ 0) : List (BoxBrick m l F) :=
  if h : i.val+1<m then
    [.bond (i,y) (⟨i.val+1,h⟩,y) a ha (opposite _ _ (by simp; omega))]
  else []

def triangle (m l : Nat) (side vertical tangent : F) (hs : side ≠ 0) (ht : tangent ≠ 0) :
    List (BoxBrick m l F) :=
  (List.finRange m).bind fun row =>
    let sites := (List.finRange m).bind fun i => (List.finRange l).map fun y => (i,y)
    let diagonal := sites.bind fun (i,y) =>
      (if row ≤ i then across i y side hs else []) ++
      (if row < i then along i y tangent ht else [])
    let advance := sites.bind fun (i,y) =>
      if row < i then [Brick.wire (c := checker) (i,y) vertical] else []
    diagonal ++ advance

def box (m l : Nat) (x z t : F) (hx : x ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) :
    List (BoxBrick m l F) :=
  let sites := (List.finRange m).bind fun i => (List.finRange l).map fun y => (i,y)
  let center := sites.bind fun (i,y) => along i y t ht
  let half := triangle m l x z t hx ht ++ center ++ (triangle m l z x t hz ht).reverse
  half ++ (sites.map fun p => Brick.wire p x) ++ half.reverse

theorem box_cancel (m l : Nat) (x z t : F) (hx : x ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (f : Spin (Fin m × Fin l) → F) (s) :
    let gates := (box m l x z t hx hz ht).map toGate
    sandwich (J checker) gates f s = (gates.map Gate.scale).prod * J checker f s :=
  physical_cancel _ _ _ _
end Checker127



