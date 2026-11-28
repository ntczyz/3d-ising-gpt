import Bands34
import Mathlib.Tactic.Abel

namespace Collective38
open BigOperators

theorem pair_degree {V : Type*} [DecidableEq V] (r e : Finset V)
    (hr : r.card = 2) (he : e.card = 2) :
    (Bands34.toggle r e).card = 2 ↔ (e ∩ r).card = 1 := by
  have h := Bands34.weight_degree r e he
  rw [hr] at h
  omega

-- f is the relative-coordinate profile extended by zero at collision.
theorem relative_hop {G : Type*} [AddCommGroup G] (a b u v : G) (f : G → ℝ) :
    f (b-(a+u)) + f (b-(a-u)) + f (b-(a+v)) + f (b-(a-v)) +
    f ((b+u)-a) + f ((b-u)-a) + f ((b+v)-a) + f ((b-v)-a) =
    2*(f (b-a+u)+f (b-a-u)+f (b-a+v)+f (b-a-v)) := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  abel_nf
  simp [two_nsmul, two_zsmul]
  ring

theorem contact_return {ι : Type*} (s : Finset ι) (b v w : ι → ℝ) (z g : ℝ)
    (forced : ∀ i ∈ s, v i = 2*g*w i)
    (row0 : z*g - 2*(∑ i ∈ s, b i*v i) = 1) :
    4*(∑ i ∈ s, b i*w i) = z - 1/g := by
  have he : (∑ i ∈ s, b i*v i) = (2*g)*(∑ i ∈ s, b i*w i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [forced i hi]
    ring
  rw [he] at row0
  have nz : g ≠ 0 := by intro h; rw [h] at row0; linarith
  field_simp [nz]
  nlinarith [row0]

-- Four labelled terminals occupy the low four bits. Three simple edges
-- use at most six labels. With boundary 15, each internal terminal edge
-- is precisely a possible 1+2 bond split in a disconnected pair product.
def edges : List Nat := (List.range 6).bind fun i =>
  ((List.range 6).filter (fun j => i < j)).map (fun j => 2^i+2^j)
def internal (e : Nat) : Int := if e &&& 15 == e then 1 else 0
def tripleCheck : Bool := edges.all fun e => edges.all fun f => edges.all fun g =>
  if e < f && f < g && (e ^^^ f ^^^ g) == 15 then
    let n := internal e + internal f + internal g
    1-n == (if n == 3 then -2 else 0)
  else true
theorem three_edge_cumulant : tripleCheck = true := by decide
-- A two-edge matching has exactly one decomposition as an unordered pairing.
def doubleCheck : Bool := edges.all fun e => edges.all fun f =>
  if e < f && (e ^^^ f) == 15 then e &&& f == 0 && internal e == 1 && internal f == 1
  else true
theorem two_edge_matching : doubleCheck = true := by decide
end Collective38

