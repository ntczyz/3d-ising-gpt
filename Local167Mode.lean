import Mathlib.Data.Bool.Basic
namespace Local167
abbrev Row := Bool × Bool × Bool × Bool

def face (y z g v w : Bool) :=
  xor (y && z && g) (xor (z && v) (y && w))

def matrix (x y z : Bool) (p : Row) : Row :=
  let (g,u,v,w) := p
  (face y z g v w, face z x g w u, face x y g u v,
    xor (x && y && z && g) (xor (y && z && u) (xor (x && z && v) (x && y && w))))

def slope (x y z a b c t : Bool) :=
  xor (y && z && (xor t (x && a)))
    (xor ((!x) && (!y) && z && b) ((!x) && (!z) && y && c))

def inverse (x y z : Bool) (q : Row) : Row :=
  let (a,b,c,t) := q
  (xor (y && z && a) (xor (x && z && b) (x && y && c)),
    slope x y z a b c t,slope y z x b c a t,slope z x y c a b t)

def test (x y z a t : Bool) :=
  ((y && z) || !(xor t (x && a))) && (y || z || !a)

def ok (x y z : Bool) (q : Row) :=
  let (a,b,c,t) := q
  test x y z a t && test y z x b t && test z x y c t

set_option maxHeartbeats 500000 in
theorem forward : ∀ x y z g u v w,
    ok x y z (matrix x y z (g,u,v,w))=true := by decide

set_option maxHeartbeats 500000 in
theorem section_on_image : ∀ x y z a b c t,ok x y z (a,b,c,t)=true →
    matrix x y z (inverse x y z (a,b,c,t))=(a,b,c,t) := by decide

theorem test_exact (x y z : Bool) (q : Row) :
    (∃ p,matrix x y z p=q) ↔ ok x y z q=true := by
  constructor
  · rintro ⟨⟨g,u,v,w⟩,rfl⟩
    exact forward x y z g u v w
  · obtain ⟨a,b,c,t⟩ := q
    exact fun h => ⟨_,section_on_image x y z a b c t h⟩
#print axioms test_exact
#print axioms section_on_image
end Local167
