import Grid204
import Mathlib.Tactic.FieldSimp

namespace Rim204
open MovingPole148 PowerSeries
noncomputable section
variable {F : Type*} [Field F] [CharZero F]

def scalar (c : F) : Rows F := PowerSeries.C _ (Polynomial.C c)

lemma bounded_scalar {I : Type*} (c : F) :
    Temp186.bounded (gauge F) (.con (scalar c) : Temp186.Relation (Polynomial F) I) := by
  refine ⟨1,one_pos,fun n => ?_⟩
  change mass _ ≤ _
  rw [scalar,coeff_C]
  split
  · unfold mass
    split <;> simp [Polynomial.natDegree_C]
  · simp [mass]

lemma scalar_inv_four : scalar (4:F)⁻¹ * 4 = 1 := by
  have s : scalar (4:F) = 4 := by rw [scalar,map_ofNat,map_ofNat]
  rw [← s,scalar,scalar,← map_mul,← map_mul,inv_mul_cancel (by norm_num),map_one,map_one]

/-- Decode (V d_V)^a (Q d_Q)^b Y^t, where Y = 4 Q d_Q - (V d_V)^2. -/
def decode (a b t : ℕ) : Temp186.Relation (Polynomial F) Grid :=
  match b with
  | 0 => .var (a,t)
  | b+1 => .mul (.con (scalar (4:F)⁻¹)) (.add (decode a b (t+1)) (decode (a+2) b t))

def unmix (F : Type*) [Field F] (i : Grid) : Temp186.Relation (Polynomial F) Grid :=
  decode i.1 i.2 0

theorem bounded_decode (a b t : ℕ) :
    Temp186.bounded (gauge F) (decode a b t) := by
  induction b generalizing a t with
  | zero => exact trivial
  | succ b ih => exact ⟨bounded_scalar _,ih _ _,ih _ _⟩

def step (w : Grid → Rows F) : ℕ → Grid → Rows F
  | 0 => w
  | t+1 => fun i => 4 * step w t (i.1,i.2+1) - step w t (i.1+2,i.2)

def encode (w : Grid → Rows F) (i : Grid) := step w i.2 (i.1,0)

theorem decodes (w : Grid → Rows F) (a b t : ℕ) :
    ev (encode w) (decode a b t) = step w t (a,b) := by
  induction b generalizing a t with
  | zero => rfl
  | succ b ih =>
    rw [decode,ev,ev,ev,ih,ih,step]
    dsimp only
    rw [sub_add_cancel,←mul_assoc,scalar_inv_four,one_mul]

/-- Recover both usual Euler indices, retaining every coefficient. -/
def ordinary (f : Rows F) (i : Grid) : Rows F := ev (table f) (unmix F i)

theorem encoded_coeff (f : Rows F) (a b t n m : ℕ) :
    (coeff _ n (ev (table f) (decode a b t))).coeff m =
    (n:F)^a * (m:F)^b * (4*(m:F)-(n:F)^2)^t * (coeff _ n f).coeff m := by
  induction b generalizing a t with
  | zero =>
    simp only [decode,ev,table,jet,coeff_mk,coeff_jet,pow_zero,mul_one]
  | succ b ih =>
    rw [decode,ev,ev,ev,scalar,coeff_C_mul,Polynomial.coeff_C_mul,
      map_add,Polynomial.coeff_add,ih,ih,pow_succ (4*(m:F)-(n:F)^2),pow_succ (m:F),pow_add]
    field_simp
    ring

theorem decoded_coeff (f : Rows F) (a b n m : ℕ) :
    (coeff _ n (ordinary f (a,b))).coeff m =
    (n:F)^a * (m:F)^b * (coeff _ n f).coeff m := by
  simp only [ordinary,unmix,encoded_coeff,pow_zero,mul_one]

theorem ordinary_free {f : Rows F} {B : ℕ → F} (h : Band f B) (hn : NoRec B)
    (p : Temp186.Relation (Polynomial F) Grid)
    (hb : Temp186.bounded (gauge F) p) (live : ∃ w, ev w p ≠ 0) :
    ev (ordinary f) p ≠ 0 := by
  obtain ⟨w,hw⟩ := live
  have hq : ev (encode w) (transport (unmix F) p) ≠ 0 := by
    rw [ev_transport]
    simp only [unmix,decodes,step,Prod.mk.eta]
    exact hw
  have ht := bounded_transport p (unmix F) hb (fun _ => bounded_decode _ _ _)
  have result := table_free h hn _ ht ⟨_,hq⟩
  rwa [ev_transport] at result

theorem no_euler_relation [TopologicalSpace F] [T2Space F]
    {f : Rows F} {B : ℕ → F} (hc : LimitPressure f) (hp : PlanarLimit B)
    (hn : NoRec B) (p : Temp186.Relation (Polynomial F) Grid)
    (hb : Temp186.bounded (gauge F) p) (live : ∃ w, ev w p ≠ 0) :
    ev (ordinary f) p ≠ 0 :=
  ordinary_free (limit_band hc hp) hn p hb live

#print axioms bounded_scalar
#print axioms scalar_inv_four
#print axioms decodes
#print axioms decoded_coeff
#print axioms ordinary_free
#print axioms no_euler_relation
end
end Rim204
