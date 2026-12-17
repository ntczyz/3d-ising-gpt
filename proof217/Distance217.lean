import Cheap217
set_option autoImplicit false
namespace Squeeze217
open Finset
noncomputable section

theorem distanceSum (n : ℕ) :
    3*(∑i∈range n,∑j∈range n,|(i:ℝ)-j|) = (n:ℝ)^3-n := by
  have s (m : ℕ) : 2*(∑i∈range m,(i:ℝ))=(m:ℝ)^2-m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [ih]
  induction n with
  | zero => simp
  | succ n ih =>
    have x : (∑i∈range n, |(n:ℝ)-i|)=(n:ℝ)*n-∑i∈range n,(i:ℝ) := by
      calc
        _ = ∑i∈range n,((n:ℝ)-i) := by
          apply sum_congr rfl
          intro i hi
          exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hi).le))
        _ = _ := by rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have y : (∑i∈range n,|(i:ℝ)-n|)=(∑i∈range n,|(n:ℝ)-i|) :=
      sum_congr rfl (fun i _ => abs_sub_comm _ _)
    simp only [sum_range_succ,sub_self,abs_zero,add_zero,sum_add_distrib,Nat.cast_succ]
    rw [y,x]
    linear_combination ih - 3 * s n

theorem threeDist {I : Type*} (E : Finset I) (d : I→ℝ) :
    (∑i∈E,∑j∈E,∑k∈E,(d i+d j+d k))=3*(E.card:ℝ)^2*(∑i∈E,d i) := by
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  ring

def square (n : ℕ) := (range n) ×ˢ (range n)
def lineD (u : ℕ×ℕ) := |(u.1:ℝ)-u.2|

theorem manhattan (n : ℕ) :
    (∑i∈square n,∑j∈square n,∑k∈square n,(lineD i+lineD j+lineD k))=
      (n:ℝ)^7-(n:ℝ)^5 := by
  rw [threeDist,square,sum_product,card_product,card_range,Nat.cast_mul]
  simp only [lineD]
  linarith only [congrArg (fun a : ℝ => (n:ℝ)^4 * a) (distanceSum n)]

theorem blockPairs (n : ℕ) (G : (ℕ×ℕ)→(ℕ×ℕ)→(ℕ×ℕ)→ℝ) (V g : ℝ)
    (e : (n:ℝ)^6*V = ∑i∈square n,∑j∈square n,∑k∈square n,G i j k)
    (h : ∀i∈square n,∀j∈square n,∀k∈square n,
      1-G i j k≤(lineD i+lineD j+lineD k)*(1-g)) :
    (n:ℝ)^6*(1-V)≤((n:ℝ)^7-(n:ℝ)^5)*(1-g) := by
  calc
    _ = ∑i∈square n,∑j∈square n,∑k∈square n,(1-G i j k) := by
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,←e]
      rw [square,card_product,card_range,Nat.cast_mul]
      ring
    _ ≤ ∑i∈square n,∑j∈square n,∑k∈square n,
        (lineD i+lineD j+lineD k)*(1-g) :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => sum_le_sum (h _ hi _ hj)))
    _ = _ := by simp only [←sum_mul,manhattan]

theorem link (g m : ℝ) (V : ℕ→ℝ) (l : g≤1) (u : m^2≤1)
    (p : ∀n:ℕ,0<n → V n-6/n≤m^2)
    (h : ∀n:ℕ,0<n → (n:ℝ)^6*(1-V n)≤((n:ℝ)^7-(n:ℝ)^5)*(1-g)) :
    (1-m^2)^2≤24*(1-g) := by
  apply discreteOpt _ _ l _ u
  intro n hn
  exact cheapBlock _ _ _ _ _ (by exact_mod_cast hn) (h _ hn) (p _ hn)

#print axioms distanceSum
#print axioms threeDist
#print axioms manhattan
#print axioms blockPairs
#print axioms link
end
end Squeeze217
