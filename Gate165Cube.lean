import Gate165Plain
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
abbrev Port := Fin 8
abbrev Cube := Tensor Port
def low := line (0:Port) 3
def high := line (4:Port) 7
def vertical (t : ℝ) : Cube :=
  bond 3 4 t (bond 2 5 t (bond 1 6 t (bond 0 7 t (vacuum Port))))
def cut (t : ℝ) : Cube :=
  bond 6 7 t (bond 5 6 t (bond 4 5 t (bond 2 3 t (bond 1 2 t (bond 0 1 t (vertical t))))))
def cube (t : ℝ) : Cube := bond 4 7 t (bond 0 3 t (cut t))
def extension (s t : ℝ) : Cube := gate 4 7 true (s*t) (gate 0 3 true (s*t) (cut t))

theorem vertical_match (t : ℝ) : matchgate (vertical t) := by
  have q := quiet_vacuum (mid (0:Port) 7)
  have u := free_pair t (by decide : (0:Port)<7) ground q
  have r := inner_quiet (t:=t) q (by decide : (0:Port)<1) (by decide : (6:Port)<7)
  have v := free_pair t (by decide : (1:Port)<6) u r
  have p := inner_quiet (t:=t) r (by decide : (1:Port)<2) (by decide : (5:Port)<6)
  have w := free_pair t (by decide : (2:Port)<5) v p
  exact adjacent t (by decide) (by decide) w

theorem cut_match (t : ℝ) : matchgate (cut t) := by
  unfold cut
  iterate 6 apply adjacent t (by decide) (by decide)
  exact vertical_match t

theorem extended (s t : ℝ) : matchgate (extension s t) :=
  preserve (preserve (cut_match t) (by decide) true (s*t)) (by decide) true (s*t)

theorem cut_parity (t : ℝ) : balanced low high (cut t) := by
  unfold cut vertical
  iterate 10 apply bond_balanced (by decide)
  exact vac_balanced _ _

theorem physical_parity (t : ℝ) : balanced low high (cube t) :=
  bond_balanced (by decide) (bond_balanced (by decide) (cut_parity t))

theorem finish_one {I : Type} [Fintype I] [LinearOrder I] {a b : I}
    {s t : ℝ} (f : Tensor I) (x : State I) (g : sign (line a b) x=s) :
    bond a b t f x = gate a b true (s*t) f x := by
  have h : mark a b true x=s := g
  rw [bond,gate,change,h,←g]
  have d := sign_sq (line a b) x
  rw [show sign (line a b) x*t*(sign (line a b) x*f (jump a b x)) =
     sign (line a b) x*sign (line a b) x*(t*f (jump a b x)) by ring,d,one_mul]

theorem choose (t : ℝ) (x : State Port) (h : sign low x=sign high x) :
    cube t x = extension (sign low x) t x := by
  have w : sign low (jump 4 7 x) = sign low x := by
    rw [jump_sign,if_neg (by decide),if_neg (by decide)]
  rw [cube,finish_one _ x (s:=sign low x) h.symm,extension,gate,gate]
  simp only [change]
  rw [finish_one (a:=0) (b:=3) (cut t) x (s:=sign low x) rfl,
    finish_one (a:=0) (b:=3) (cut t) (jump 4 7 x) (s:=sign low x) w]

theorem two_sectors (t : ℝ) (x : State Port) :
    cube t x =
    if sign low x=sign high x then
      if sign low x=1 then extension 1 t x else extension (-1) t x
    else 0 := by
  split
  · rename_i h
    rw [choose t x h]
    have k := sq_eq_one_iff.mp (show sign low x^2=1 by rw [sq,sign_sq])
    split
    · rename_i g; rw [g]
    · rename_i g; rw [k.resolve_left g]
  · rename_i h
    exact not_ne_iff.mp (fun g => h (physical_parity t x g))

#print axioms cut_match
#print axioms extended
#print axioms physical_parity
#print axioms two_sectors
end Gate165
