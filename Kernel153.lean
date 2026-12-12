import FlowMix153
open Finset Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Disjoint153
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q α : ℝ} {G : Finset (I × I)} {h : Config I → ℝ}

def transition (M : Mat I) (α : ℝ) (h : Config I → ℝ) (i j : Config I) :=
  M i j*h j / (α*h i)
def square (h : Config I → ℝ) (i : Config I) := h i*h i
def cover (q : ℝ) (N : ℕ) := ((q^2)^N)^2

theorem uniformV (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (i k j : Config I) : V t i j ≤ (q^2)^Fintype.card I*V t k j := by
  let F := fun a => xor (i a) (k a)
  have e : Tile148.flip F i=k := by
    funext a
    simp only [Tile148.flip,F]
    have b (x y : Bool) : (if xor x y then !x else x)=y := by cases x <;> cases y <;> rfl
    exact b _ _
  have k' := Pauli149.vertical_ratio t ht lt F i j
  rw [physical_ratio t q ht hq hc,inv_pow,e,inv_mul_le_iff (by positivity)] at k'
  exact k'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right (one_le_pow_of_one_le hq 2) (card_le_univ _)) (vertical_pos t ht lt k j).le)

theorem four (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (G : Finset (I × I)) (i j k l : Config I) :
    T t q G k j*T t q G i l ≤ cover q (Fintype.card I) * (T t q G i j*T t q G k l) := by
  have p := zero_lt_one.trans_le hq
  have nh := Pauli149.half_pos q p G
  have a := uniformV ht lt hq hc k i j
  have b := uniformV ht lt hq hc i k l
  have m := mul_le_mul a b (vertical_pos t ht lt _ _).le
    ((vertical_pos t ht lt _ _).le.trans a)
  have c := mul_le_mul_of_nonneg_left m
    (mul_nonneg (mul_nonneg (nh i).le (nh j).le) (mul_nonneg (nh k).le (nh l).le))
  simp only [T,Matrix.mul_diagonal,Matrix.diagonal_mul,cover]
  convert c using 1 <;> ring

theorem kernel_sum (eig : PositivePair t q G α h) (i : Config I) :
    ∑ j,transition (T t q G) α h i j = 1 := by
  have k : ∑ j,T t q G i j*h j=α*h i := eig.eigen i
  simp only [transition,←sum_div,k,div_self (mul_pos eig.root (eig.positive i)).ne']

theorem kernel_invariant (eig : PositivePair t q G α h) (j : Config I) :
    ∑ i,square h i * transition (T t q G) α h i j = square h j := by
  have e (i) : square h i * transition (T t q G) α h i j =
      square h j * transition (T t q G) α h j i := by
    have a := eig.root
    have b := eig.positive i
    have c := eig.positive j
    have s : T t q G i j=T t q G j i := congrArg (fun M : Mat I => M j i) (symmetric t q G)
    unfold square transition
    rw [s]
    field_simp
    ring
  rw [sum_congr rfl (fun i _ => e i),←mul_sum,kernel_sum eig,mul_one]

theorem row_contrast (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (eig : PositivePair t q G α h) (i j k : Config I) :
    transition (T t q G) α h k j ≤
      cover q (Fintype.card I)*transition (T t q G) α h i j := by
  let P := transition (T t q G) α h
  let c := cover q (Fintype.card I)
  have a (l : Config I) : P k j * P i l ≤ c * P i j * P k l := by
    have h1 := eig.root
    have h2 := eig.positive i
    have h3 := eig.positive k
    dsimp only [P,transition]
    rw [div_mul_div_comm,←mul_div_assoc c,div_mul_div_comm,mul_comm (α*h k)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have b := mul_le_mul_of_nonneg_right (four ht lt hq hc G i j k l)
      (mul_pos (eig.positive j) (eig.positive l)).le
    dsimp only [c]
    convert b using 1 <;> ring
  have m := sum_le_sum (s:=univ) fun l _ => a l
  dsimp only [P] at m
  rw [←mul_sum,←mul_sum,kernel_sum eig,kernel_sum eig,mul_one,mul_one] at m
  exact m

theorem genuine (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (eig : PositivePair t q G α h) :
    Mixing (transition (T t q G) α h) (square h) (1/(2*cover q (Fintype.card I))) := by
  let c := cover q (Fintype.card I)
  have c1 : 1≤c := one_le_pow_of_one_le
    (one_le_pow_of_one_le (one_le_pow_of_one_le hq _) _) _
  have cp : 0<2*c := by linarith
  refine ⟨kernel_sum eig,fun i => mul_self_nonneg _,eig.unit,kernel_invariant eig,
    div_pos zero_lt_one cp,(div_lt_one cp).mpr (by linarith),?_⟩
  intro i j
  let P := transition (T t q G) α h
  have np : 0≤P i j := (div_pos
    (mul_pos (entry_pos _ _ ht lt hq G i j) (eig.positive j)) (mul_pos eig.root (eig.positive i))).le
  have e := sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left
    (row_contrast ht lt hq hc eig i j k) (show 0≤square h k from mul_self_nonneg _))
  have u : ∑ i,square h i=1 := eig.unit
  rw [kernel_invariant eig,←sum_mul,u,one_mul] at e
  rw [div_mul_eq_mul_div,one_mul,div_le_iff cp,mul_comm _ (2*cover _ _)]
  exact e.trans (mul_le_mul_of_nonneg_right (by change c≤2*c; linarith) np)

#print axioms four
#print axioms kernel_invariant
#print axioms row_contrast
#print axioms genuine
end Disjoint153
