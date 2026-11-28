import Jet37Families
namespace Jet37Budget
-- All costs below are doubled. The input chart degree offset is r;
-- (l,r) denotes the J block from relative grade l to r in row order.
theorem insert_block (l r n m h v : ℤ) (bond : 2*h=2*n+r-l)
    (input : v≤2*m-|r|) : 2*h+v≤2*(n+m)-l := by
  linarith [le_abs_self r]
theorem lower_delay (l n cost : ℤ) (low : l≤0)
    (joined : cost≤2*(n+l)-l) : cost≤2*n-|l| := by
  rw [abs_of_nonpos low]; linarith
theorem upper_block (l n cost : ℤ) (high : 0≤l)
    (joined : cost≤2*n-l) : cost≤2*n-|l| := by simpa [abs_of_nonneg high] using joined
theorem den_series (d n m a b : ℤ) (A : a≤2*n-|d|) (B : b≤2*m) :
    a+b≤2*(n+m)-|d| := by linarith
theorem vacuum_head (d n m v : ℤ) (c : v≤2*m-|d|) : 2*n+v≤2*(n+m) := by
  linarith [abs_nonneg d]
theorem gram_product (d n m a b : ℤ) (left : a≤2*n-|d|) (right : b≤2*m-|d|) :
    a+b≤2*(n+m) := by linarith [abs_nonneg d]
theorem chain_product (n m a b : ℤ) (left : a≤2*n) (right : b≤2*m) :
    a+b≤2*(n+m) := by linarith
-- Degree of the numerator after putting every path over the same (B+1)-st power.
theorem degree_bound (B r s : ℤ) (sparse : s≤B) :
    3*r+(r+s-1)+4*(B+1-r)≤5*B+3 := by linarith
end Jet37Budget
