import Single154Perron
open Tile148 Pauli149 Mirror150 Channel154 IsingPair150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "EJ" => Finset ((Unit⊕Unit⊕J)×(Unit⊕Unit⊕J))

/-- All but the first contact spin remain in the two-step trajectory. -/
def channel (t : ℝ) (E : Finset ((Unit⊕J)×(Unit⊕J))) (b : Config (Unit⊕J) → ℝ)
    (n : ℕ) (x : Config J) :=
  (forward t E^n *ᵥ b) (Sum.elim plus x)

theorem channel_eq (t : ℝ) (E : Finset ((Unit⊕J)×(Unit⊕J))) (b : Config (Unit⊕J) → ℝ) (n : ℕ) :
    channel t E b n = observed (transfer (V t) (ports t E)) plus (b ∘ split.symm) n := by
  funext x
  exact reindex_pow (I:=Config (Unit⊕J)) (J:=Bit × Config J) split
    (ports_split t E) b n (Sum.elim plus x)

theorem channel_second (t : ℝ) (E : Finset ((Unit⊕J)×(Unit⊕J))) (b : Config (Unit⊕J) → ℝ) (n : ℕ) :
    channel t E b (n+2) =
      r t • ((ports t E plus+ports t E minus) *ᵥ channel t E b (n+1)) -
      t • ((ports t E minus*ports t E plus) *ᵥ channel t E b n) := by
  simp only [channel_eq]
  exact second _ _ _ _

def minor (t : ℝ) (E : EJ) (b : Bit) : Mat J :=
  fun x y => V t x y * plane t E (Sum.elim plus (Sum.elim b y))

def keep (t : ℝ) (E : EJ) (b : Bit) :=
  r t^2 • minor t E b+s t^2 • left invert (minor t E b)

def jump (t : ℝ) (E : EJ) (b : Bit) :=
  (r t*s t) • (minor t E b+left invert (minor t E b))

def coupled (t : ℝ) (E : EJ) : Sq (Bit × Config J) :=
  fun x y => if x.1 () = y.1 () then keep t E y.1 x.2 y.2 else jump t E y.1 x.2 y.2

theorem vert_one (t : ℝ) (b d : Bit) (x y : Config J) :
    V t (Sum.elim b x) (Sum.elim d y)=V t b d * V t x y :=
  Bridge153.vertical t (Sum.elim b x) (Sum.elim d y)

theorem inv_elim (b : Bit) (x : Config J) :
    invert (Sum.elim b x)=Sum.elim (invert b) (invert x) := by
  funext i;cases i <;> rfl

theorem dual_split (t : ℝ) (E : EJ) (x y : Config (Unit⊕J)) :
    even t (ports t E) invert x y=coupled t E (split x) (split y) := by
  let a := x ∘ Sum.inl
  let b := y ∘ Sum.inl
  let u := x ∘ Sum.inr
  let v := y ∘ Sum.inr
  have l : Sum.elim a u=x := split.left_inv x
  have m : Sum.elim b v=y := split.left_inv y
  rw [←l,←m]
  change even t (ports t E) invert (Sum.elim a u) (Sum.elim b v) =
    coupled t E (a,u) (b,v)
  obtain ⟨aa,ab,ba,bb⟩ := entries t
  have mp : invert (plus : Bit)=minus := rfl
  have mm : invert minus=plus := rfl
  rcases casesBit a with e|e <;> rcases casesBit b with d|d <;>
    rw [e,d] <;>
    simp only [even,ports,left,coupled,keep,jump,minor,Matrix.smul_apply,Matrix.add_apply,
      smul_eq_mul,inv_elim,mp,mm,vert_one,aa,ab,ba,bb] <;>
    simp only [plus,minus,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] <;> ring

theorem dual_root (t : ℝ) (E : EJ) (z : ℝ) :
    Root (forward t E) z ↔ Root (coupled t E) z :=
  (ports_root t E z).trans (reindex_root split (dual_split t E) z)

theorem jump_even (t : ℝ) (E : EJ) (b : Bit) (v : Config J → ℝ) :
    (jump t E b *ᵥ v) ∘ invert=jump t E b *ᵥ v := by
  funext x
  apply sum_congr rfl
  intro y _
  simp only [jump,left,Matrix.smul_apply,Matrix.add_apply,inv_inv _,smul_eq_mul]
  ring

theorem minor_pos {t : ℝ} (ht : 0<t) (lt : t<1) (E : EJ) (b : Bit) (x y : Config J) :
    0<minor t E b x y := mul_pos (vertical_pos t ht lt _ _) (plane_pos t ht lt _ _)

theorem keep_pos {t : ℝ} (ht : 0<t) (lt : t<1) (E : EJ) (b : Bit) (x y : Config J) :
    0<keep t E b x y := by
  have rp : 0<r t := by unfold r;linarith
  have sp := spos lt
  simp only [keep,left,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact add_pos (mul_pos (by positivity) (minor_pos ht lt _ _ _ _))
    (mul_pos (by positivity) (minor_pos ht lt _ _ _ _))

theorem jump_pos {t : ℝ} (ht : 0<t) (lt : t<1) (E : EJ) (b : Bit) (x y : Config J) :
    0<jump t E b x y := by
  have rp : 0<r t := by unfold r;linarith
  simp only [jump,left,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact mul_pos (mul_pos rp (spos lt)) (add_pos (minor_pos ht lt _ _ _ _) (minor_pos ht lt _ _ _ _))

#print axioms channel_second
#print axioms dual_root
#print axioms jump_even
#print axioms jump_pos
end Single154
