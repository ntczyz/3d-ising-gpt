import Collective39

namespace Jets39
-- Agreement k means equality of coefficients of all degrees strictly below k.
-- This isolates the iteration step from the specific model and the analytic
-- existence of the fixed point.
theorem fixed_jet {X : Type*} (agree : Nat → X → X → Prop) (T : X → X)
    (step : ∀ k a b, agree k a b → agree (k+2) (T a) (T b))
    (f x : X) (fixed : T f = f) (j : Nat) (initial : agree j x f) (n : Nat) :
    agree (j+2*n) (T^[n] x) f := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    have h := step _ _ _ ih
    rw [fixed] at h
    simpa [Nat.mul_succ,Function.iterate_succ_apply',Nat.add_assoc] using h
end Jets39

namespace Jets39
-- Local algebra in any commutative ring of truncated temperature series.
-- A and B are two source numerators, U and V inverse vacuum weights.
theorem even_update_gain {R : Type*} [CommRing R]
    (t A B U V d e : R) (k m : Nat) (hn : A-B=t^k*d)
    (hu : U-V=t^k*e) :
    t^(m+2)*A*U-t^(m+2)*B*V=t^(k+2)*(t^m*(d*U+B*e)) := by
  have h : A*U-B*V=t^k*(d*U+B*e) := by
    calc A*U-B*V = (A-B)*U+B*(U-V) := by ring
         _ = _ := by rw [hn,hu]; ring
  calc _ = t^(m+2)*(A*U-B*V) := by ring
       _ = _ := by rw [h,pow_add,pow_add]; ring

theorem unit_difference {R : Type*} [CommRing R] (u v a b t e : R) (k : Nat)
    (ha : a*u=1) (hb : b*v=1) (hd : b-a=t^k*e) :
    u-v=t^k*(u*v*e) := by
  calc u-v = u*(b*v)-v*(a*u) := by rw [ha,hb]; ring
       _ = u*v*(b-a) := by ring
       _ = _ := by rw [hd]; ring
end Jets39
