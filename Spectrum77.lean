import Certificate77
namespace Spectrum77
open Certificate77

-- For these two primes all unreduced convolution coefficients are less than 2^32:
-- even the longest product is bounded by 1152*1021^2.
def pack (a : V) : Nat := a.foldr (fun x b => (b <<< 32)+x) 0
def unpack (p n a : Nat) : V := Id.run do
  let mut b := a
  let mut v := Array.mkEmpty n
  for _ in [:n] do
    v := v.push ((b % 4294967296)%p)
    b := b >>> 32
  return v
def conv (p n : Nat) (a b : V) := unpack p n (pack a*pack b)
def diff (p n : Nat) (a b : V) : V :=
  (Array.range n).map (fun i => (a.getD i 0+p-b.getD i 0)%p)
def padded (n : Nat) (a : V) := (Array.range n).map (fun i => a.getD i 0)

-- Reverse the high coefficients and multiply by the inverse reversed divisor.
def mulmod (p : Nat) (m : Factor) (a b : V) : V := Id.run do
  let n := m.f.size-1
  let prod := conv p (2*n) a b
  let qrev := conv p n ((prod.extract n (2*n)).reverse) m.reciprocal
  return diff p n prod (conv p n qrev.reverse m.f)

def powmod (p : Nat) (m : Factor) (a : V) (k : Nat) : V := Id.run do
  let mut base := a
  let mut v := #[1]
  for j in [:k.log2+1] do
    if k.testBit j then v := mulmod p m v base
    base := mulmod p m base base
  return v

def rabin (p : Nat) (m : Factor) : Bool := Id.run do
  let n := m.f.size-1
  let one := padded n #[1]
  let x := padded n #[0,1]
  if m.f[n]! != 1 || conv p n m.f.reverse m.reciprocal != one then return false
  let xp := powmod p m x p
  let mut cols := Array.mkEmpty n
  let mut col := one
  for _ in [:n] do
    cols := cols.push (pack col)
    col := mulmod p m col xp
  let mut v := x
  for k in [1:n+1] do
    let mut a := 0
    for i in [:n] do a := a+v[i]!*cols[i]!
    v := unpack p n a
    for (j,inv) in m.checks do
      if j==k && mulmod p m (diff p n v x) inv != one then return false
  return v==x && (List.range (n+1)).all (fun q =>
    !(decide (Nat.Prime q) && n%q==0) || m.checks.any (fun z => z.1==n/q))

theorem frobenius1013 : fs1013.all (rabin 1013) = true := by native_decide
theorem frobenius1021 : fs1021.all (rabin 1021) = true := by native_decide

def degrees (s : Array Factor) := s.toList.map (fun a => a.f.size-1)
theorem exclusion :
    ((degrees fs1013).sublists.map List.sum).all (fun d =>
      !((degrees fs1021).sublists.map List.sum).contains d || d==0 || d==576) = true := by
  native_decide
theorem primes : Nat.Prime 1013 ∧ Nat.Prime 1021 := by native_decide
end Spectrum77
