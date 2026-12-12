import Gate165Torus
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid165
open Gate165

theorem bij (i : Axis) : Function.Bijective (oriented i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · change ∀ a b : Port, oriented i a=oriented i b → a=b
    cases i <;> decide
  · simp [Corner,Port]

variable {I J H : Type}

def localFrame (m : Block I J H → Axis) (d : Bool) :
    (Cell I J H × Port) ≃ Cell I J H × Corner where
  toFun b := (b.1,oriented (m (d,b.1)) b.2)
  invFun w := (w.1,(Equiv.ofBijective _ (bij (m (d,w.1)))).symm w.2)
  left_inv := by
    rintro ⟨v,i⟩
    exact Prod.ext rfl ((Equiv.ofBijective _ (bij (m (d,v)))).symm_apply_apply i)
  right_inv := by
    rintro ⟨v,c⟩
    exact Prod.ext rfl ((Equiv.ofBijective _ (bij (m (d,v)))).apply_symm_apply c)

def rotate (d : Bool) (a : Corner) : Corner := (xor d a.1,xor d a.2.1,xor d a.2.2)

theorem twice (d : Bool) (a : Corner) : rotate d (rotate d a)=a := by
  cases d <;> simp [rotate]

def corners (e : Motion I J H) (d : Bool) : Cell I J H × Corner ≃ Site I J H where
  toFun w := location e (d,w.1) w.2
  invFun a := (translated (unshift e) d (rotate d a.2) a.1,rotate d a.2)
  left_inv := by
    rintro ⟨v,c⟩
    change (translated (unshift e) d (rotate d (rotate d c)) (translated e d c v),
      rotate d (rotate d c))=(v,c)
    simp [twice,translated,unshift,lift_inv]
  right_inv := by
    rintro ⟨v,c⟩
    change (translated e d (rotate d c) (translated (unshift e) d (rotate d c) v),
      rotate d (rotate d c))=(v,c)
    simp [twice,translated,unshift,lift_inv']

def frame (e : Motion I J H) (m : Block I J H → Axis) (d : Bool) :
    Cell I J H × Port ≃ Site I J H := (localFrame m d).trans (corners e d)

theorem to_site (e : Motion I J H) (m : Block I J H → Axis) (d : Bool)
    (v : Cell I J H) (i : Port) : frame e m d (v,i)=layout e m (d,v) i := rfl

#print axioms bij
#print axioms frame
end Grid165
