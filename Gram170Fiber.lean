import Gate165Network
open Gate165 Finset
open scoped BigOperators
noncomputable section
namespace Gram170

-- j,k denote the parities of b_y,b_z; r,t are the two transverse corner bits.
def q (u j k r t : Bool) : ℝ := spin (r && xor k u) * spin (t && xor j u)

theorem rowX (u j k r t : Bool) : q u j k r t * q u j k r t=1 := by
  rw [q,←sq,mul_pow,spin_sq,spin_sq,one_mul]

theorem rowY (u j k r t : Bool) :
    q u j k r t * q u j k (!r) t=spin (xor k u) := by
  rw [q,q,mul_mul_mul_comm,←sq (spin (t && xor j u)),spin_sq,mul_one]
  cases r <;> simp [spin]

theorem swap (u j k r t : Bool) : q u j k r t=q u k j t r := mul_comm _ _

theorem rowZ (u j k r t : Bool) :
    q u j k r t * q u j k r (!t)=spin (xor j u) := by
  rw [swap u j k,swap u j k,rowY]

theorem double_flip (u j k r t : Bool) :
    q u j k r t * q u j k (!r) (!t)=spin j * spin k := by
  have h (a b : Bool) :
      spin (a && b)*spin ((!a) && b)=spin b := by cases a <;> simp [spin]
  rw [q,q,mul_mul_mul_comm,h,h,spin_xor,spin_xor,mul_mul_mul_comm,←sq,spin_sq,mul_one,mul_comm]

theorem row_cancel (u k : Bool) : spin (xor k u)+spin (xor (!k) u)=0 := by
  cases u <;> cases k <;> norm_num [spin]

theorem colX (u v j k : Bool) :
    (∑ r : Bool,∑ t : Bool,q u j k r t*q v j k r t)=
      if u=v then 4 else 0 := by
  cases u <;> cases v <;> cases j <;> cases k <;>
    norm_num [Fintype.sum_bool,q,spin]

theorem colY (u j k r : Bool) :
    (∑ t : Bool,q u j k r t * q u (!j) k (!r) t)=0 := by
  cases u <;> cases j <;> cases k <;> cases r <;>
    norm_num [Fintype.sum_bool,q,spin]

theorem colZ (u j k t : Bool) :
    (∑ r : Bool,q u j k r t * q u j (!k) r (!t))=0 := by
  simp only [swap u j k,swap u j (!k)]
  exact colY u k j t

#print axioms rowX
#print axioms rowY
#print axioms double_flip
#print axioms colX
#print axioms colY
#print axioms colZ
end Gram170
