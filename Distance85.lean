import Count59

namespace Distance85
open BigOperators

-- At level k, assign sign -1 above the cut and +1 below it.
def cutSign (h k : Nat) : ℤ := if k<h then -1 else 1

def crosses (k : Nat) (e : Nat × Nat) : Nat :=
  if cutSign e.1 k = cutSign e.2 k then 0 else 1

theorem no_cross (es : List (Nat × Nat)) (k : Nat)
    (zero : (es.map (crosses k)).sum = 0) :
    (es.map (fun e => cutSign e.1 k * cutSign e.2 k)).prod = 1 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons] at zero
    have z : crosses k e = 0 := by omega
    have tail : (es.map (crosses k)).sum = 0 := by omega
    simp only [List.map_cons, List.prod_cons, ih tail, mul_one]
    unfold crosses at z
    unfold cutSign at *
    split_ifs at * <;> norm_num at *

theorem budget (es : List (Nat × Nat)) (H : Nat)
    (short : ∀ e ∈ es, e.1 ≤ e.2+1 ∧ e.2 ≤ e.1+1) :
    (∑ k ∈ Finset.range H, (es.map (crosses k)).sum) ≤ es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := short e (by simp)
    have step : ∀ k, crosses k e ≤ (if k=min e.1 e.2 then 1 else 0) := by
      intro k
      unfold crosses cutSign
      split_ifs <;> simp_all <;> omega
    have one : (∑ k ∈ Finset.range H, crosses k e) ≤ 1 := by
      calc
        _ ≤ ∑ k ∈ Finset.range H, (if k=min e.1 e.2 then 1 else 0) :=
          Finset.sum_le_sum (fun k _ => step k)
        _ ≤ 1 := by simp; split_ifs <;> omega
    have tail := ih (fun f hf => short f (by simp [hf]))
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]
    simpa [Nat.add_comm] using Nat.add_le_add one tail

-- The source expansion supplies this boundary character for every cut.
theorem degree_bound (es : List (Nat × Nat)) (H : Nat)
    (short : ∀ e ∈ es, e.1 ≤ e.2+1 ∧ e.2 ≤ e.1+1)
    (sources : ∀ k < H, (es.map (fun e => cutSign e.1 k * cutSign e.2 k)).prod = -1) :
    H ≤ es.length := by
  have pos : ∀ k < H, 1 ≤ (es.map (crosses k)).sum := by
    intro k hk
    by_contra! hn
    have := no_cross es k (by omega)
    linarith [sources k hk]
  calc
    H = ∑ _k ∈ Finset.range H, (1:Nat) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun k hk => pos k (Finset.mem_range.mp hk))
    _ ≤ es.length := budget es H short

end Distance85

namespace Distance85

-- Directions indexed by axis, with the sign in the low bit.
-- At a vertex on the axial path A=0 points back, B=1 points onward.
def corners : List (Nat × Nat) :=
  ((List.range 6).product (List.range 6)).filter (fun p => p.1/2 != p.2/2)

theorem square_insertions :
    (corners.filter (fun p => p.2 != 1)).length=20 ∧
    (corners.filter (fun p => p.1 != 0 && p.2 != 1 && p.2 != 0)).length=12 ∧
    (corners.filter (fun p => p.1 != 0 && p.2 != 0)).length=16 := by decide

-- Wj counts ordinary lattice walks of length d+2j to (d,0,0).
-- Nonbacktracking resolvent, earliest square insertion, partition normalization.
theorem cubic_coefficients (d : ℚ) :
    let W1 := (d+2)*(2*d+3)
    let W2 := (d+4)*(d+3)/2+2*(d+4)*(d+3)*(d+2)
                +36*(d+4)*(d+3)*(d+2)*(d+1)/24
    W1-(5*(d+1)+1)=2*d*(d+1) ∧
      W2-(5*(d+3)+1)*W1+25*(d+2)*(d+1)/2+5*(d+1)
         -(20+12*(d-1)+16)-4*d=d*(3*d+5)*(d^2+3*d+6)/2 := by
  dsimp
  constructor <;> ring

theorem honeycomb_coefficients (d : ℚ) :
    let W1 := (d+1)*(d+3)
    let W2 := (d+2)*(d+1)*((d+4)*(d+3)+2)/4+(d+2)^3
    W1-(4*d+3)=d^2 ∧
      W2-(4*d+7)*W1+2*(2*d+1)*(2*d+3)=(d*(d-1)/2)^2+2*d := by
  dsimp
  constructor <;> ring

-- Partial summation over any number of Ising neighbors; the pair is
-- (even, odd) for the numerator and denominator of the conditional mean.
noncomputable def parityWeights (ws : List ℝ) : ℝ × ℝ :=
  match ws with
  | [] => (1,0)
  | w::tail =>
    let (e,o) := parityWeights tail
    (e+w*o,o+w*e)

theorem parity_products (ws : List ℝ) :
    let p := parityWeights ws
    p.1+p.2=(ws.map (fun w => 1+w)).prod ∧
    p.1-p.2=(ws.map (fun w => 1-w)).prod := by
  induction ws with
  | nil => norm_num [parityWeights]
  | cons w tail ih =>
    rcases ih with ⟨hp,hm⟩
    simp only [parityWeights,List.map_cons,List.prod_cons]
    rw [← hp, ← hm]
    constructor <;> ring

end Distance85
