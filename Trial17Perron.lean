import Mathlib.Algebra.Group.Defs

namespace Trial17Perron

variable {I H X R : Type*} [Monoid R]

def transfer (T : I → X → X) : List I → X → X
  | [], x => x
  | i :: w, x => T i (transfer T w x)

def lookup (shift : I → H → H) (f : I → H → R) : List I → H → R × H
  | [], h => (1,h)
  | i :: w, h =>
    let p := lookup shift f w h
    (p.1 * f i p.2, shift i p.2)

-- For lower bounds use pointwise ≤, for upper bounds pointwise ≥.
theorem scalarSandwich (rel : X → X → Prop)
    (trans : ∀ {a b c}, rel a b → rel b c → rel a c)
    (refl : ∀ x, rel x x) (scale : R → X → X)
    (one : ∀ x, scale 1 x = x)
    (prod : ∀ r s x, scale (r*s) x = scale r (scale s x))
    (scMono : ∀ r {a b}, rel a b → rel (scale r a) (scale r b))
    (T : I → X → X) (mono : ∀ i {a b}, rel a b → rel (T i a) (T i b))
    (hom : ∀ i r x, T i (scale r x) = scale r (T i x))
    (v : H → X) (shift : I → H → H) (f : I → H → R)
    (localBound : ∀ i h, rel (scale (f i h) (v (shift i h))) (T i (v h)))
    (w : List I) (h : H) :
    rel (scale (lookup shift f w h).1 (v (lookup shift f w h).2))
        (transfer T w (v h)) := by
  induction w with
  | nil => simpa [lookup, transfer, one] using refl (v h)
  | cons i w ih =>
    simp only [lookup, transfer, prod]
    apply trans (scMono _ (localBound i _))
    rw [← hom]
    exact mono i ih
end Trial17Perron
