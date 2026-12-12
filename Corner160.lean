import Pauli149H
open Finset Tile148
open Pauli149 (pair pair_sq plane spin_sq)
open scoped BigOperators
noncomputable section
namespace Corner160
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I
local notation "E" => Finset (I×I)

def char (S : E) (x : U) := ∏ e ∈ S,pair x e
def closed (S T : E) := ∀ a : U,char S a * char T a=1

theorem mix_spin (x a : U) (i : I) :
    spin (Tile148.flip x a i)=spin (x i)*spin (a i) := by
  cases m : x i <;> cases n : a i <;> simp [Tile148.flip,spin,m,n]

theorem mix_pair (x a : U) (e : I×I) :
    pair (Tile148.flip x a) e=pair x e*pair a e := by
  rw [pair,mix_spin,mix_spin,pair,pair]
  ring

theorem mix_char (S : E) (a x : U) :
    char S (Tile148.flip a x)=char S a * char S x := by
  simp only [char,mix_pair,prod_mul_distrib]

theorem vanish (S T : E) (z : ¬closed S T) : ∑ x,char S x*char T x=0 := by
  unfold closed at z
  push_neg at z
  obtain ⟨a,h⟩ := z
  have p := Equiv.sum_comp (Equiv.ofBijective _ (show Function.Involutive (Tile148.flip a)
    from flip_twice a).bijective) (fun x => char S x*char T x)
  change (∑ x,char S (Tile148.flip a x)*char T (Tile148.flip a x))=_ at p
  have q : (char S a*char T a-1)*(∑ x,char S x*char T x)=0 := by
    rw [sub_mul,one_mul,sub_eq_zero,mul_sum]
    refine Eq.trans (sum_congr rfl (fun x _ => ?_)) p
    rw [mix_char,mix_char]
    ring
  exact (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr h)

open Classical in
theorem even_sum (S T : E) :
    ∑ x,char S x*char T x = if closed S T then 2^Fintype.card I else 0 := by
  split
  · rename_i e
    unfold closed at e
    simp only [e,sum_const,card_univ,nsmul_eq_mul,mul_one,Config,Fintype.card_fun,
      Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  · exact vanish _ _ (by assumption)

theorem pair_on (a : U) (e : I×I) :
    1+pair a e = if a e.1=a e.2 then 2 else 0 := by
  cases h : a e.1 <;> cases k : a e.2 <;> norm_num [pair,h,k,spin]

def agree (S : E) (a : U) := ∀ e ∈ S,a e.1=a e.2

instance (S : E) (a : U) : Decidable (agree S a) := by unfold agree; infer_instance

theorem active (t : ℝ) (e : I×I) (x a : U) :
    (1+t*pair x e)*(1+t*pair (Tile148.flip x a) e) =
    (if a e.1=a e.2 then 2*t*pair x e else 0)+(1+t^2*pair a e) := by
  rw [mix_pair]
  have p : (if a e.1=a e.2 then 2*t*pair x e else 0)=(1+pair a e)*t*pair x e := by
    rw [pair_on]
    split <;> ring
  rw [p]
  linear_combination t^2 * pair a e * pair_sq x e

theorem active_prod (t : ℝ) (S : E) (x a : U) :
    (∏ e ∈ S,if a e.1=a e.2 then 2*t*pair x e else 0)=
      if agree S a then (2*t)^S.card * char S x else 0 := by
  split
  · rename_i h
    rw [char,←prod_const,←prod_mul_distrib]
    exact prod_congr rfl (fun e he => if_pos (h e he))
  · rename_i k
    unfold agree at k
    push_neg at k
    obtain ⟨e,he,p⟩ := k
    exact prod_eq_zero he (if_neg p)

#print axioms even_sum
#print axioms active
#print axioms active_prod
end Corner160
