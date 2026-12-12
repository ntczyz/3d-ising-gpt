import Bridge153Slope
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank Disjoint153
open Pauli149 (Mat T plus)
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J

def response (R m : ℕ) (t : ℝ) (X : Mat J) (y : ℝ) (w : List J)
    (f : W → W → ℝ) (s : ℝ) :=
  process R (iterate t R m (y • tilt X s f)) w plus plus

def ratio (R m : ℕ) (t : ℝ) (X : Mat J) (y : ℝ) (w : List J) (f : W → W → ℝ) :=
  deriv (response R m t X y w f) 0 /
    deriv (response R m t X y w (fun _ _ => 1)) 0

variable {t q y : ℝ} {R : ℕ} {u : List I} {w : List J} {G : Finset (J × J)}

theorem tilted_triangle (R : ℕ) (u : List I) (all : ∀ i,i∈u) (nd : u.Nodup)
    (w : List J) (t q y : ℝ) (hq : 0<q) (G : Finset (J × J)) (f : W → W → ℝ) :
    (fun s => test R (order u w) (tilt (T t q (union ∅ G)) s (readRight I f)) y) =
      response R u.length t (T t q G) y w f := by
  funext s
  apply isolated_factor R u all nd w t q y (tilt (T t q G) s f)
  intro i j
  dsimp only [tilt,readRight]
  rw [tensor t q hq,mul_assoc]

theorem response_slope (all : ∀ i,i∈u) (nd : u.Nodup) (hq : 0<q) (f : W → W → ℝ) :
    HasDerivAt (response R u.length t (T t q G) y w f)
      (total (T t q (union ∅ G)) y R (order u w) 1 (charge (readRight I f) plus)) 0 := by
  rw [←tilted_triangle R u all nd w t q y hq]
  exact test_slope _ _ _ _ _

theorem response_span (all : ∀ i,i∈u) (nd : u.Nodup) (hq : 0<q) :
    HasDerivAt (response R u.length t (T t q G) y w (fun _ _ => 1))
      (total (T t q (union ∅ G)) y R (order u w) 1 span) 0 := by
  rw [←tilted_triangle R u all nd w t q y hq]
  exact test_span _ _ _ _

theorem physical_ratio (all : ∀ i,i∈u) (nd : u.Nodup) (hq : 0<q)
    (root : test R (order u w) (T t q (union ∅ G)) y=1) (k : ℕ) (f : W → W → ℝ) :
    physical (T t q (union ∅ G)) y R (order u w) k f =
      ratio R u.length t (T t q G) y w f := by
  rw [physical,average_slope _ _ _ _ _ root,ratio,
    ←tilted_triangle R u all nd w t q y hq G f,
    ←tilted_triangle R u all nd w t q y hq G (fun _ _ => 1)]
  rfl

theorem response_pos (all : ∀ i,i∈u) (nd : u.Nodup) (ht : 0<t) (lt : t<1)
    (hq : 1≤q) (root : IsRoot (T t q (union ∅ G)) (order u w) R y) :
    0 < deriv (response R u.length t (T t q G) y w (fun _ _ => 1)) 0 := by
  rw [(response_span all nd (zero_lt_one.trans_le hq)).deriv]
  exact span_pos (fun i j => (entry_pos t q ht lt hq _ i j).le) root.1
    (Nat.succ_pos _) root.2

theorem pair_response (ht : 0<t) (lt : t<1) (hq : 1≤q)
    {n m : ℕ} {x : ℝ} (pair : Pair t q G w n m x y) :
    0 < deriv (response (n+2) m t (T t q G) y w (fun _ _ => 1)) 0 ∧
    ∀ (k : ℕ) (f : W → W → ℝ),
      physical (T t q (union (dots m) G)) y (n+2) (order (List.finRange m) w) k f =
        ratio (n+2) m t (T t q G) y w f := by
  constructor
  · simpa only [List.length_finRange] using response_pos List.mem_finRange
      (List.nodup_finRange m) ht lt hq pair.2
  · intro k f
    simpa only [List.length_finRange] using physical_ratio List.mem_finRange
      (List.nodup_finRange m) (zero_lt_one.trans_le hq) pair.2.2 k f

#print axioms tilted_triangle
#print axioms response_slope
#print axioms response_span
#print axioms physical_ratio
#print axioms response_pos
#print axioms pair_response
end Bridge153
