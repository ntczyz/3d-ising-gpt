import Cross189
import Feedback189

/-! Sitewise feedback bounds, with the three pairing inequalities
supplied by actual finite Gibbs sums. -/
namespace Kernel189
open GraphSources105 Cross189 Feedback189
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (E : Finset I) (a b : I → V) (K : ℝ)
def G (x y : V) := spin E a b K (ends x y)

theorem symm (x y : V) : G E a b K x y=G E a b K y x := by
  unfold G
  rw [show ends x y=ends y x by funext v; simp only [ends]; omega]

theorem all_three (hk : 0≤K) (x i j k : V) :
    let g := G E a b K
    let u := J E a b K x i j k
    0≤u ∧ u≤g x i*g j k ∧ u≤g x j*g i k ∧ u≤g x k*g i j := by
  have a1 := physical E a b K hk x i j k
  have a2 := physical E a b K hk x j i k
  have a3 := physical E a b K hk x k i j
  have sw (v w : V) : ends v w=ends w v := by funext u; simp only [ends]; omega
  have b2 : (fun v => ends x j v+ends i k v) = (fun v => ends x i v+ends j k v) :=
    by funext v; simp only [ends]; omega
  have b3 : (fun v => ends x k v+ends i j v) = (fun v => ends x i v+ends j k v) :=
    by funext v; simp only [ends]; omega
  have p : J E a b K x j i k=J E a b K x i j k := by
    unfold J
    rw [sw j i,b2]
    ring
  have q : J E a b K x k i j=J E a b K x i j k := by
    unfold J
    rw [sw k j,sw k i,b3]
    ring
  rw [p] at a2
  rw [q] at a3
  dsimp only [G]
  exact ⟨a1.1, a1.2.trans_eq (mul_comm _ _), a2.2.trans_eq (mul_comm _ _),
    a3.2.trans_eq (mul_comm _ _)⟩

def term (x y i j k : V) :=
  let g := G E a b K
  kernel (g x i*g j k) (g x j*g i k) (g x k*g i j)
        (g y i*g j k) (g y j*g i k) (g y k*g i j)
        (J E a b K x i j k) (J E a b K y i j k)
def reference (x y i j k : V) :=
  let g := G E a b K
  off (g x i*g j k) (g x j*g i k) (g x k*g i j)
      (g y i*g j k) (g y j*g i k) (g y k*g i j)

theorem point (hk : 0≤K) (x y i j k : V) :
    -reference E a b K x y i j k/3 ≤ term E a b K x y i j k ∧
    term E a b K x y i j k ≤ reference E a b K x y i j k := by
  obtain ⟨p,l,m,n⟩ := all_three E a b K hk x i j k
  obtain ⟨q,s,t,u⟩ := all_three E a b K hk y i j k
  exact bounds p q l m n s t u

def triple (t : V → V → V → ℝ) := ∑ i, ∑ j, ∑ k, t i j k
def chain (x y i j k : V) :=
  let g := G E a b K
  g x i*g i j*g j k*g k y
def feedback (x y : V) := triple (term E a b K x y)
def fourth (x y : V) := triple (chain E a b K x y)

theorem swap12 (f : V → V → V → ℝ) :
    triple (fun i j k => f j i k) = triple f := by
  unfold triple
  rw [Finset.sum_comm]

theorem swap23 (f : V → V → V → ℝ) :
    triple (fun i j k => f i k j) = triple f := by
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem avg (f : V → V → V → ℝ) :
    triple (fun i j k => (f i j k+f i k j+f j i k+f j k i+f k i j+f k j i)/6) =
      triple f := by
  have ij := swap12 f
  have jk := swap23 f
  have jki := (swap12 (fun i j k => f i k j)).trans jk
  have kij := (swap23 (fun i j k => f j i k)).trans ij
  have kji := (swap12 (fun i j k => f k i j)).trans kij
  unfold triple at *
  simp only [←Finset.sum_div,Finset.sum_add_distrib]
  linarith only [ij,jk,jki,kij,kji]

theorem sum_ref (x y : V) : triple (reference E a b K x y) = fourth E a b K x y := by
  unfold fourth
  rw [←avg (chain E a b K x y)]
  congr 1
  funext i j k
  dsimp only [reference,chain,off]
  rw [symm E a b K y i,symm E a b K y j,symm E a b K y k,
      symm E a b K j i,symm E a b K k i,symm E a b K k j]
  ring

theorem winding_bound (hk : 0≤K) (x y : V) :
    -fourth E a b K x y/3 ≤ feedback E a b K x y ∧
     feedback E a b K x y ≤ fourth E a b K x y := by
  rw [←sum_ref]
  unfold feedback triple
  constructor
  · simp only [← Finset.sum_neg_distrib,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => (point E a b K hk x y i j k).1
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => (point E a b K hk x y i j k).2

#print axioms all_three
#print axioms point
#print axioms sum_ref
#print axioms winding_bound
end
end Kernel189
