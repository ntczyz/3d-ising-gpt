import Distance217
import Quad223
set_option autoImplicit false
namespace Release224
open Finset Squeeze217

theorem lineFirst (n : ℕ) : 2*(∑i∈range n,(i:ℝ))=(n:ℝ)^2-n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ];push_cast;linarith

theorem lineSecond (n : ℕ) :
    6*(∑i∈range n,(i:ℝ)^2)=(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ];push_cast;linarith

theorem squareDistance (n : ℕ) :
    6*(∑i∈range n,∑j∈range n,((i:ℝ)-j)^2)=(n:ℝ)^4-(n:ℝ)^2 := by
  have e : (∑i∈range n,∑j∈range n,((i:ℝ)-j)^2)=
      2*(n:ℝ)*(∑i∈range n,(i:ℝ)^2)-2*(∑i∈range n,(i:ℝ))^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul,←mul_sum,←sum_mul]
    ring
  rw [e]
  linarith only [congrArg (fun x:ℝ=>x^2) (lineFirst n),
    congrArg (fun x:ℝ=>n*x) (lineSecond n)]

theorem cubeDistance (n : ℕ) :
    2*(∑i∈square n,∑j∈square n,∑k∈square n,(lineD i^2+lineD j^2+lineD k^2))=
      (n:ℝ)^8-(n:ℝ)^6 := by
  rw [threeDist (square n) (fun i=>lineD i^2),square,sum_product,card_product,card_range,
    Nat.cast_mul]
  simp only [lineD,sq_abs]
  linarith only [congrArg (fun x:ℝ=>(n:ℝ)^4*x) (squareDistance n)]

theorem cubeAverage (n : ℕ) (G : (ℕ×ℕ)→(ℕ×ℕ)→(ℕ×ℕ)→ℝ) (d : ℝ)
    (h : ∀ i j k, G i j k≤(lineD i^2+lineD j^2+lineD k^2)*d) :
    2*(∑i∈square n,∑j∈square n,∑k∈square n,G i j k)≤((n:ℝ)^8-(n:ℝ)^6)*d := by
  rw [←cubeDistance,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [sum_mul]
  exact sum_le_sum fun i _=>sum_le_sum fun j _=>sum_le_sum fun k _=>h i j k

#print axioms lineFirst
#print axioms lineSecond
#print axioms squareDistance
#print axioms cubeDistance
#print axioms cubeAverage
end Release224
