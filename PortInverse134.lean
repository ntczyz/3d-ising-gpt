import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring

/-! Finite transverse-layer inversion for commuting parity translations.
No division is required for the product identity. -/
namespace PortInverse134
variable {E P R : Type*} [AddCommMonoid P] [CommRing R]

def bond (b : P) (w : R) (f : P → R) (s : P) := f s + w * f (s+b)

theorem bond_commute (a b : P) (u v : R) (f : P → R) :
    bond a u (bond b v f) = bond b v (bond a u f) := by
  funext s
  simp only [bond, add_right_comm s a b]
  ring

theorem bond_cancel (b : P) (hb : b+b=0) (w : R) (f : P → R) :
    bond b w (bond b (-w) f) = fun s => (1-w^2)*f s := by
  funext s
  simp only [bond, add_assoc s b b, hb, add_zero]
  ring

def layer (ends : E → P) (w : E → R) : List E → (P → R) → (P → R)
  | [],f => f
  | e::es,f => bond (ends e) (w e) (layer ends w es f)

theorem slide (ends : E → P) (w : E → R) (es : List E) (b : P) (v : R) (f : P → R) :
    layer ends w es (bond b v f) = bond b v (layer ends w es f) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [layer, ih]
    exact bond_commute _ _ _ _ _

def factor (w : E → R) (es : List E) := (es.map (fun e => 1-(w e)^2)).prod

theorem cancel_layer (ends : E → P) (h : ∀ e, ends e+ends e=0) (w : E → R)
    (es : List E) (f : P → R) :
    layer ends w es (layer ends (fun e => -w e) es f) =
      fun s => factor w es * f s := by
  induction es with
  | nil => simp [layer, factor]
  | cons e es ih =>
    simp only [layer, slide, bond_cancel (ends e) (h e), ih]
    funext s
    simp [factor, mul_assoc]

/-- Put T=D B(w), T'=Dinv B(-w). Multiplication by the indicated site
diagonals gives T D T' Dinv = c I, without constructing matrix inverses. -/
def diag (d : P → R) (f : P → R) (s : P) := d s * f s

theorem transfer_cancel (ends : E → P) (h : ∀ e, ends e+ends e=0) (w : E → R)
    (es : List E) (d di : P → R) (hi : ∀ s, d s * di s=1) (f : P → R) :
    diag d (layer ends w es (diag d (diag di (layer ends (fun e => -w e) es (diag di f))))) =
      fun s => factor w es * f s := by
  have cancel (g : P → R) : diag d (diag di g) = g := by
    funext s
    simp [diag, ← mul_assoc, hi]
  rw [cancel, cancel_layer ends h]
  funext s
  change d s * (factor w es * (di s * f s)) = _
  calc
    _ = (d s * di s) * (factor w es * f s) := by ring
    _ = _ := by rw [hi, one_mul]

#print axioms bond_cancel
#print axioms cancel_layer
#print axioms transfer_cancel

theorem layer_scale (ends : E → P) (w : E → R) (es : List E) (r : R) (f : P → R) :
    layer ends w es (fun s => r * f s) = fun s => r * layer ends w es f s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext s
    simp only [layer, ih, bond]
    ring

/-- An eigenfunction of T at eigenvalue l gives the conjugated function
Di f for the reversed layer. This equality also holds without dividing by l. -/
theorem eigen_reverse (ends : E → P) (h : ∀ e, ends e+ends e=0) (w : E → R)
    (es : List E) (d di : P → R) (hi : ∀ s, d s * di s=1) (l : R) (f : P → R)
    (eig : diag d (layer ends w es f) = fun s => l*f s) :
    ∀ s, l * diag di (layer ends (fun e => -w e) es (diag di f)) s =
      factor w es * diag di f s := by
  have vac : layer ends w es f = fun s => l * diag di f s := by
    funext s
    have he := congrFun eig s
    change d s * layer ends w es f s = l * f s at he
    calc
      _ = (d s * di s) * (layer ends w es f s) := by rw [hi, one_mul]
      _ = di s * (d s * layer ends w es f s) := by ring
      _ = _ := by rw [he]; unfold diag; ring
  have rev := cancel_layer ends h (fun e => -w e) es f
  simp only [neg_neg] at rev
  rw [vac, layer_scale] at rev
  intro s
  have hv := congrFun rev s
  change l * layer ends (fun e => -w e) es (diag di f) s =
    factor (fun e => -w e) es * f s at hv
  have hfactor : factor (fun e => -w e) es = factor w es := by simp [factor]
  rw [hfactor] at hv
  change l * (di s * _) = factor w es * (di s * f s)
  calc
    _ = di s * (l * layer ends (fun e => -w e) es (diag di f) s) := by ring
    _ = _ := by rw [hv]; ring

#print axioms eigen_reverse
end PortInverse134
