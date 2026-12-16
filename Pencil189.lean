import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Exact resolvent reduction and even-order truncation for round 189.
R may be a commutative ring of series in the temperature. -/
namespace Pencil189

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Multiplication by W turns (z W^-1 - E)y = E u into this equation.
The term u in z R(z) u = u + y has no pole at z=1. -/
theorem change_resolvent (W E : V →ₗ[R] V) (z : R) (u y r : V)
    (sol : z • y - W (E y) = W (E u))
    (direct : z • r - W (E r) = u)
    (uniq : ∀ a b : V, z • a - W (E a) = z • b - W (E b) → a=b) :
    z • r = u+y := by
  apply uniq
  calc
    _ = z • (z • r - W (E r)) := by rw [map_smul,map_smul,smul_sub]
    _ = z • u := by rw [direct]
    _ = _ := by rw [smul_add,map_add,map_add,← sol]; abel

theorem scalar (B : V →ₗ[R] V →ₗ[R] R) (z : R) (u y r : V)
    (eq : z • r=u+y) : z*B u r=B u u+B u y := by
  rw [← smul_eq_mul,← map_smul,eq,map_add]

variable (A : V →ₗ[R] V →ₗ[R] R) (j : V →ₗ[R] R)
def value (w : V) := 2*j w - A w w

theorem stationary (x w : V) (sym : ∀ a b, A a b=A b a)
    (s : ∀ a, A x a=j a) :
    j x - value A j w = A (x-w) (x-w) := by
  rw [value,map_sub A,LinearMap.sub_apply,map_sub,map_sub,s x,s w,sym w x,s w]
  ring

theorem doubled (t : R) (d : ℕ) (x w e : V) (sym : ∀ a b, A a b=A b a)
    (s : ∀ a, A x a=j a) (err : x-w=t^d • e) :
    j x - value A j w = t^(2*d) * A e e := by
  rw [stationary A j x w sym s,err,map_smul A,LinearMap.smul_apply,map_smul,
      smul_eq_mul,smul_eq_mul,two_mul,pow_add,mul_assoc]

/-- Iterating the preconditioned regular pencil costs one degree per step. -/
def iterate (t : R) (H : V →ₗ[R] V) (b : V) : ℕ → V
  | 0 => 0
  | k+1 => b + t • H (iterate t H b k)

theorem error (t : R) (H : V →ₗ[R] V) (b x : V)
    (sol : x=b+t • H x) (d : ℕ) :
    ∃ e, x - iterate t H b d=t^d • e := by
  induction d with
  | zero => exact ⟨x,by simp [iterate]⟩
  | succ d ih =>
    obtain ⟨e,w⟩ := ih
    refine ⟨H e,?_⟩
    calc
      _ = t • H (x-iterate t H b d) := by
        rw [iterate,map_sub,smul_sub]
        exact (congrArg (fun q => q - (b + t • H (iterate t H b d))) sol).trans
          (by abel)
      _ = _ := by rw [w,map_smul,← mul_smul,pow_succ']

theorem half_order (t : R) (H : V →ₗ[R] V) (b x : V)
    (sol : x=b+t • H x) (sym : ∀ a b, A a b=A b a)
    (s : ∀ a, A x a=j a) (k : ℕ) :
    ∃ c, j x - value A j (iterate t H b (k+1)) = t^(2*k+2) * c := by
  obtain ⟨e,h⟩ := error t H b x sol (k+1)
  exact ⟨A e e, by rw [← Nat.mul_succ]; exact doubled A j t (k+1) x _ e sym s h⟩

/-- Diagonal congruence moves one half of each negative power to
each argument. The source and response scalar transform together. -/
def scaled (L : V →ₗ[R] V) : V →ₗ[R] V →ₗ[R] R :=
  { toFun := fun x => (A (L x)).comp L
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

theorem congruence (L : V →ₗ[R] V) (x y : V) (eq : x=L y)
    (s : ∀ a, A x a=j a) :
    (∀ w, scaled A L y w=(j.comp L) w) ∧ j x=(j.comp L) y := by
  subst x
  exact ⟨fun w => s (L w),rfl⟩

theorem scale_high (t inv : R) (e : t*inv=1) (r : ℕ) :
    t^r * inv^(2*r) * t^r = 1 := by
  calc
    _ = (t*inv)^(2*r) := by rw [mul_pow,two_mul,pow_add]; ring
    _ = _ := by rw [e,one_pow]

#print axioms change_resolvent
#print axioms scalar
#print axioms stationary
#print axioms doubled
#print axioms error
#print axioms half_order
#print axioms congruence
#print axioms scale_high
end Pencil189
