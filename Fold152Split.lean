import Fold152Odd
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I E : Type*} [DecidableEq I]
local notation "S" => Finset I

def LocalTo (P : S) (f : S → ℝ) :=
  ∀ x y, (∀ i∈P, (i∈x ↔ i∈y)) → f x=f y

theorem LocalTo.mul {P : S} {f g : S → ℝ} (hf : LocalTo P f) (hg : LocalTo P g) :
    LocalTo P (fun x => f x*g x) :=
  fun x y e => congrArg₂ (· * ·) (hf x y e) (hg x y e)

theorem local_chi {B P : S} (h : B⊆P) : LocalTo P (chi B) := by
  intro x y e
  exact prod_congr rfl (fun i hi => by simp [spin,e i (h hi)])

theorem local_mag {B P : S} (h : B⊆P) : LocalTo P (mag B) := by
  intro x y e
  exact sum_congr rfl (fun i hi => by simp [spin,e i (h hi)])

theorem local_onSet [Fintype E] {w : E → S → ℝ} {T : E → S}
    (hw : ∀ e, LocalTo (T e) (w e)) (P : S) : LocalTo P (onSet w T P) := by
  intro x y h
  apply prod_congr rfl
  intro e he
  simp [enabled] at he
  exact hw e _ _ (fun i hi => h i (he hi))

def splice (P x y : S) := (x∩P) ∪ (y\P)

theorem splice_mem (P x y : S) (i : I) :
    i∈splice P x y ↔ if i∈P then i∈x else i∈y := by
  by_cases e : i∈P <;> simp [splice,e]

def exchange (P : S) (z : S × S) := (splice P z.1 z.2,splice P z.2 z.1)

theorem exchange_inv (P : S) : Function.Involutive (exchange P) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> ext i <;> by_cases h : i∈P <;> simp [exchange,splice_mem,h]

variable [Fintype I]

def pad (I : Type*) [Fintype I] [DecidableEq I] := Z (fun _ : Finset I => (1:ℝ))

theorem pad_pos : 0 < pad I := Zpos (fun _ => one_pos)

theorem split_sum {P : S} {f g : S → ℝ} (hp : LocalTo P f) (hq : LocalTo Pᶜ g) :
    Z (fun x => f x*g x)*pad I = Z f*Z g := by
  have l (x y : S) : f (splice P x y)=f x :=
    hp _ _ (fun i hi => by simp [splice_mem,hi])
  have r (x y : S) : g (splice P x y)=g y :=
    hq _ _ (fun i hi => by simp [splice_mem,mem_compl.mp hi])
  have z := Equiv.sum_comp (Equiv.ofBijective _ (exchange_inv P).bijective)
    (fun z : S × S => f z.1*g z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at z
  change (∑ x,∑ y,f (splice P x y)*g (splice P x y)) =
    ∑ x,∑ _y : S, f x*g x at z
  simp only [l,r] at z
  unfold pad Z
  rw [sum_mul,sum_mul]
  simp only [mul_sum,mul_one]
  exact z.symm

theorem split_mom {P : S} {f g a b : S → ℝ}
    (hp : LocalTo P f) (hq : LocalTo Pᶜ g) (ha : LocalTo P a) (hb : LocalTo Pᶜ b)
    (pf : ∀ x,0<f x) (pg : ∀ x,0<g x) :
    (∑ x,f x*g x*(a x*b x))*pad I = Z f*Z g*(mean f a*mean g b) := by
  have h := split_sum (hp.mul ha) (hq.mul hb)
  have k (x) : f x*g x*(a x*b x)=f x*a x*(g x*b x) := by ring
  simp only [k]
  unfold mean
  rw [←mul_div_mul_comm,mul_div_cancel₀ _ (mul_pos (Zpos pf) (Zpos pg)).ne']
  exact h

structure Split (H u : S → ℝ) (a b : S → S → ℝ) : Prop where
  hp : ∀ x, 0 < H x
  up : ∀ x, 0 < u x
  left : ∀ P, LocalTo P (a P)
  right : ∀ P, LocalTo Pᶜ (b P)
  ap : ∀ P x,0<a P x
  bp : ∀ P x,0<b P x
  change : ∀ P x,H x*u (flip Pᶜ x)=a P x*b P x

def colors (a b : S → S → ℝ) (P : S) := Z (a P)*Z (b P)

variable {H u : Finset I → ℝ} {a b : Finset I → Finset I → ℝ}

theorem Split.pos (h : Split H u a b) (P : S) : 0 < colors a b P :=
  mul_pos (Zpos (h.ap P)) (Zpos (h.bp P))

theorem Split.total (h : Split H u a b) (G : S → S → ℝ) :
    (∑ P, (∑ x,a P x*b P x*G x (flip Pᶜ x))*pad I) =
    (∑ x, ∑ y,H x*u y*G x y)*pad I := by
  rw [←sum_mul,sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  have e (P : S) : flip Pᶜ x=flip x Pᶜ := union_comm _ _
  simp only [←h.change,e]
  exact (sum_compl (fun y => H x*u (flip x y)*G x (flip x y))).trans
    (shift_sum x (fun y => H x*u y*G x y))

theorem Split.norm (h : Split H u a b) : Z (colors a b) = Z H*Z u*pad I := by
  have t := h.total (fun _ _ => 1)
  simp only [mul_one,←mul_sum,←sum_mul] at t
  unfold Z colors
  simp only [←show ∀ P,Z (fun x => a P x*b P x)*pad I=Z (a P)*Z (b P)
    from fun P => split_sum (h.left P) (h.right P)]
  unfold Z at *
  simpa only [←sum_mul] using t

theorem Split.project (h : Split H u a b) (A B F : S → ℝ)
    (hyp : ∀ P,(∑ x,a P x*b P x*(A x+B (flip Pᶜ x)))*pad I=colors a b P*F P) :
    mean H A + mean u B=mean (colors a b) F := by
  have t := h.total (fun x y => A x+B y)
  have q (x y) : H x*u y*(A x+B y)=(H x*A x)*u y+H x*(u y*B y) := by ring
  simp only [hyp,q,sum_add_distrib,←mul_sum,←sum_mul] at t
  unfold mean
  rw [h.norm]
  have et : moment (colors a b) F=(moment H A*Z u+Z H*moment u B)*pad I := t
  rw [et]
  have pp := Zpos h.hp
  have qq := Zpos h.up
  have rr := pad_pos (I:=I)
  field_simp
  ring

#print axioms split_mom
#print axioms Split.norm
#print axioms Split.project
end Fold152
