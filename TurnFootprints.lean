import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TurnFootprints
abbrev P := ℤ × ℤ × ℤ
def level (p : P) := p.1+p.2.1+p.2.2
def key (p : P) : P :=
  let n := level p
  (p.1-(n+2)/3,p.2.1-(n+1)/3,p.2.2-n/3)
def forward (p : P) : P :=
  if level p%3=0 then (p.1+1,p.2.1,p.2.2)
  else if level p%3=1 then (p.1,p.2.1+1,p.2.2)
  else (p.1,p.2.1,p.2.2+1)
theorem key_forward (p : P) : key (forward p) = key p := by
  rcases p with ⟨x,y,z⟩
  unfold forward
  split <;> (try split) <;> simp_all only [key,level,Prod.mk.injEq] <;>
    constructor <;> (try constructor) <;> omega

def neighbours (p : P) : Finset P :=
  {(p.1+1,p.2.1,p.2.2),(p.1-1,p.2.1,p.2.2),
   (p.1,p.2.1+1,p.2.2),(p.1,p.2.1-1,p.2.2),
   (p.1,p.2.1,p.2.2+1),(p.1,p.2.1,p.2.2-1)}
abbrev visible (p : P) := ((key p).1+2*(key p).2.1)%3 ≠ 0
def touch (p : P) := ((neighbours p).filter (fun q => ¬ visible q)).image key

theorem opposite_arms :
    touch (1,0,1) = {(0,0,0)} ∧
    touch (-1,0,1) = {(-1,-1,2),(-2,1,1)} ∧
    visible (1,0,1) ∧ visible (-1,0,1) ∧
    visible (0,1,1) ∧ visible (0,-1,1) := by decide
theorem disjoint_arms : Disjoint (touch (1,0,1)) (touch (-1,0,1)) := by decide

-- For the x,y,z word the color on each level is x+2y minus 0 or 1
-- modulo 3 (prefix residues 0,1,0). Adjacent rail centers in one diamond
-- are the two corners of the same square.
def colour (p : P) : ℤ :=
  (p.1+2*p.2.1-(if level p%3=1 then 1 else 0))%3
def addAxis (p : P) (i : ℤ) : P :=
  if i%3=0 then (p.1+1,p.2.1,p.2.2)
  else if i%3=1 then (p.1,p.2.1+1,p.2.2)
  else (p.1,p.2.1,p.2.2+1)
-- p is the start of the two-step path. Swapping the two steps
-- gives the private color-one corner; adding either ordering ends on color zero.
theorem diamond (p : P) (hp : colour p=0) :
    let n := level p
    let h := addAxis p n
    let d := addAxis p (n+1)
    colour h=0 ∧ colour d=1 ∧
    addAxis h (n+1) = addAxis d n ∧ colour (addAxis h (n+1))=0 := by
  rcases p with ⟨x,y,z⟩
  simp only [level] at *
  unfold colour at *
  simp only [level] at *
  by_cases h0 : (x+y+z)%3=0 <;> by_cases h1 : (x+y+z)%3=1 <;>
    simp (disch := omega) only [addAxis,level,if_pos,if_neg,Prod.mk.injEq] at hp ⊢ <;>
    (repeat' constructor) <;> ring_nf at hp ⊢ <;> omega

-- Unnormalized factors use a=exp(2K), g=exp(2h).
noncomputable def up (a g : ℝ) := g*a+1/a
noncomputable def down (a g : ℝ) := g/a+a
theorem path_det (a g : ℝ) (ha : 0<a) :
    up a g*down a g-(g+1)^2=g*(a-1/a)^2 := by
  unfold up down; field_simp; ring
theorem path_cap (a g : ℝ) (ha : 0<a) :
    (g+1)^2*(a+1/a)^2-4*up a g*down a g=(g-1)^2*(a-1/a)^2 := by
  unfold up down; field_simp; ring
noncomputable def crossRatio (a g : ℝ) := up a g*down a g/(g+1)^2
theorem path_range (a g : ℝ) (ha : 0<a) (hg : 0<g) :
    1 ≤ crossRatio a g ∧ crossRatio a g ≤ (a+1/a)^2/4 := by
  have hd : 0<(g+1)^2 := by positivity
  have h₁ := path_det a g ha
  have h₂ := path_cap a g ha
  unfold crossRatio
  constructor
  · apply (le_div_iff hd).mpr
    nlinarith [mul_nonneg hg.le (sq_nonneg (a-1/a))]
  · apply (div_le_div_iff hd (by norm_num : (0:ℝ)<4)).mpr
    nlinarith [mul_nonneg (sq_nonneg (g-1)) (sq_nonneg (a-1/a))]
theorem diamond_cap (a g h : ℝ) (ha : 0<a) (hg : 0<g) (hh : 0<h) :
    1 ≤ crossRatio a g * crossRatio a h ∧
    crossRatio a g * crossRatio a h ≤ ((a+1/a)^2/4)^2 := by
  obtain ⟨g₁,g₂⟩ := path_range a g ha hg
  obtain ⟨h₁,h₂⟩ := path_range a h ha hh
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr g₁) (sub_nonneg.mpr h₁)]
  · rw [pow_two]
    exact mul_le_mul g₂ h₂ (by linarith) (by positivity)
theorem contraction_parameter (t : ℝ) (h : 0≤t) (ht : t<1) :
    0 ≤ 2*t^2/(1+t^4) ∧ 2*t^2/(1+t^4)<1 := by
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    have hp : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+t by linarith)]
    nlinarith [sq_pos_of_pos hp]

-- An additive log factor missing even one of the tested variables drops out.
def diff (f : Bool → ℝ) := f true - f false
theorem missing_arm (f : Bool → Bool → Bool → ℝ) :
    diff (fun a => diff (fun _b => diff (fun c => diff (fun d => f a c d)))) = 0 := by
  simp [diff]
theorem missing_first (f : Bool → Bool → Bool → ℝ) :
    diff (fun _a => diff (fun b => diff (fun c => diff (fun d => f b c d)))) = 0 := by
  simp [diff]

noncomputable section
def spin (b : Bool) : ℝ := if b then 1 else -1
def star (t : ℝ) (a b c d : Bool) :=
  ((1+t*spin a)*(1+t*spin b)*(1+t*spin c)*(1+t*spin d) +
   (1-t*spin a)*(1-t*spin b)*(1-t*spin c)*(1-t*spin d))/2
def parity (even : Bool) (f : Bool → Bool → Bool → Bool → ℝ) :=
  ([true,false].map fun a => ([true,false].map fun b => ([true,false].map fun c =>
    f a b c (if even then xor (xor a b) c else !(xor (xor a b) c))).prod).prod).prod
theorem star_ratio (t : ℝ) :
    parity true (star t)*(1+t^2)^8 =
      parity false (star t)*((1+t^2)^4-(2*t)^4)^2 := by
  simp [parity,star,spin]
  ring

theorem star_sign (t : ℝ) (hp : 0<t) (hl : t<1) :
    0 < 1-(2*t/(1+t^2))^4 ∧ 1-(2*t/(1+t^2))^4 < 1 := by
  have hpos : 0 < 2*t/(1+t^2) := by positivity
  have hlt : 2*t/(1+t^2)<1 := by
    apply (div_lt_one (by positivity)).mpr
    nlinarith [sq_pos_of_pos (sub_pos.mpr hl)]
  constructor
  · exact sub_pos.mpr (pow_lt_one hpos.le hlt (by decide : (4:ℕ)≠0))
  · linarith [pow_pos hpos 4]
end
open scoped BigOperators in
theorem three_cycle_glue {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (u v w : Ω → ℝ) :
    (∑ x, ∑ y, ∑ z, if x=y ∧ x=z then u x*v y*w z else 0) =
    ∑ x, u x*v x*w x := by
  classical
  simp [ite_and]

-- Bases of xy, xz and yz faces in a period-two edge partition.
def xy (x y : ℤ) : Bool := decide (x%2=0 ∧ y%2=0)
def xz (x z : ℤ) : Bool := decide (x%2=1 ∧ z%2=0)
def yz (y z : ℤ) : Bool := decide (y%2=1 ∧ z%2=1)
theorem face_cover (x y z : ℤ) :
    ([xy x y,xy x (y-1),xz x z,xz x (z-1)].count true = 1) ∧
    ([xy x y,xy (x-1) y,yz y z,yz y (z-1)].count true = 1) ∧
    ([xz x z,xz (x-1) z,yz y z,yz (y-1) z].count true = 1) := by
  by_cases hx : x%2=0 <;> by_cases hy : y%2=0 <;> by_cases hz : z%2=0 <;>
    simp (disch := omega) only [xy,xz,yz,decide_eq_true,decide_eq_false] <;> decide

theorem square_choices (t : ℝ) (faces : ℕ) :
    (List.range faces).foldl (fun acc _ => acc + t^4*acc) 1 = (1+t^4)^faces := by
  induction faces with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ]
    ring
end TurnFootprints
