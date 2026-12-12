import Gate166Bijection
import Gate166Palette
open Gate165 Vacuum166 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid166
abbrev Tag := Bool × Port
def mask (r : Tag) := rep r.1 r.2

theorem dual (s : State Port) (f : Cube) (y : State Port) :
    ∑ b : Bool,f (move s b y)=both s f y := by
  rw [Fintype.sum_bool,both,add_comm]
  rfl

theorem integrated (f : Cube) :
    ∑ r : Tag,both all (both fz (both fy (both fx f))) (mask r)=∑ y,f y := by
  have q := Equiv.sum_comp (Equiv.ofBijective _ code_bij) f
  change (∑ r,f (code r))=∑ y,f y at q
  rw [←q]
  simp only [Fintype.sum_prod_type,code,dual,mask,Tag]

theorem inversion (f : Cube) (x : State Port) :
    ∑ y,chi x y * walsh f y=256 * f x := by
  have e := Gate165.inverse f x
  have p : (2:ℝ)^Fintype.card Port=256 := by norm_num [Port]
  rw [p] at e
  refine Eq.trans ?_ e
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

theorem compressed (t : ℝ) (x : State Port) :
    (∑ r : Tag,orbit t x (mask r)) = 256 * cube t x := by
  exact (integrated (test t x)).trans (inversion (cube t) x)

def amplitude (t : ℝ) (z y : State Port) :=
    ((1+chi z all) * (gx t y + chi z fx * gx (-t) y) *
        (gy t y + chi z fy * gy (-t) y) * (gz t y + chi z fz * gz (-t) y))/256

theorem local_terms (t : ℝ) (x : State Port) :
    cube t x = ∑ r : Tag,amplitude t x (mask r)*chi (mask r) x := by
  apply mul_left_cancel₀ (show (256:ℝ)≠0 by norm_num)
  rw [←compressed,mul_sum]
  refine sum_congr rfl (fun r _ => ?_)
  rw [factor,chi_sym (mask r),amplitude]
  ring

#print axioms integrated
#print axioms compressed
#print axioms local_terms
end Grid166
