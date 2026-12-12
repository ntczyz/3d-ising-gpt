import Pauli149Sandwich
open scoped BigOperators Matrix
namespace Mirror149
open Finset Tile148 Diagonal148 Pauli149
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def vstay (t : ℝ) := (1+t^2)/2
def vflip (t : ℝ) := (1-t^2)/2
def hstay (q : ℝ) := (q+q⁻¹)/2
def hflip (q : ℝ) := (q-q⁻¹)/2

theorem v_site (t : ℝ) (b x y : Bool) :
    (∑ z : Bool, edge t x z * (spin z * edge t (if b then !z else z) y)) =
      t*spin x*delta (if b then !x else x) y := by
  cases b <;> cases x <;> cases y <;>
    norm_num [Fintype.sum_bool, edge, spin, delta] <;> ring

theorem v_open (t : ℝ) (b x y : Bool) :
    (∑ z : Bool, edge t x z * edge t (if b then !z else z) y) =
      vflip t * delta (!(if b then !x else x)) y +
      vstay t * delta (if b then !x else x) y := by
  cases b <;> cases x <;> cases y <;>
    norm_num [Fintype.sum_bool, edge, spin, delta,vflip,vstay] <;> ring

def free (S : Finset I) := univ \ S
def vwt (t : ℝ) (S B : Finset I) :=
    t^S.card * vflip t ^ B.card * vstay t ^ (free S \ B).card

theorem v_expand (t : ℝ) (S : Finset I) (G : Config I) :
    V t * (word S G * V t) =
      ∑ B ∈ (free S).powerset, vwt t S B • word S (turn G B) := by
  ext x y
  let f (i : I) (z : Bool) :=
    edge t (x i) z * ((if i ∈ S then spin z else 1) *
      edge t (if G i then !z else z) (y i))
  have fac (z : Config I) :
      V t x z * (word S G * (V t : Mat I)) z y = ∏ i, f i (z i) := by
    rw [left_word]
    simp only [f, V, Matrix.of_apply, chi, color, prod_mul_distrib,Tile148.flip]
    rw [←prod_filter]
    simp
  have plain (i : I) (hi : i ∈ free S) :
      (∑ z, f i z) =
        (vflip t * delta (!(Tile148.flip G x i)) (y i) +
         vstay t * delta (Tile148.flip G x i) (y i)) := by
    simp only [f,if_neg (mem_sdiff.mp hi).2,one_mul]
    exact v_open _ _ _ _
  have signed (i : I) (hi : i ∈ S) :
      (∑ z, f i z) = t*spin (x i)*delta (Tile148.flip G x i) (y i) := by
    simp only [f,if_pos hi]
    exact v_site _ _ _ _
  have complement : univ \ free S = S := by ext i; simp [free]
  have h := prod_univ_sum (fun _ : I => (univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  rw [Matrix.mul_apply, sum_congr rfl (fun z _ => fac z), ←h,
    ← prod_sdiff (subset_univ (free S)), complement,
    prod_congr rfl (fun i hi => signed i hi),
    prod_congr rfl (fun i hi => plain i hi), prod_mul_distrib,prod_mul_distrib,
    prod_add (fun i => vflip t * delta (!(Tile148.flip G x i)) (y i))
      (fun i => vstay t * delta (Tile148.flip G x i) (y i)),
    mul_sum, Matrix.sum_apply]
  apply sum_congr rfl
  intro B hb
  rw [Matrix.smul_apply, smul_eq_mul,prod_mul_distrib,prod_mul_distrib,
    prod_const,prod_const,prod_const]
  change _ = vwt t S B * (if Tile148.flip (turn G B) x=y then chi S x else 0)
  rw [show (if Tile148.flip (turn G B) x=y then chi S x else 0) =
     (if Tile148.flip (turn G B) x=y then (1:ℝ) else 0)*chi S x by split <;> simp,
     ←assemble G x y (free S) B (mem_powerset.mp hb),complement]
  unfold vwt chi color
  ring

def equalEdges (E : Finset (I × I)) (G : Config I) :=
    E.filter (fun e => G e.1=G e.2)

def hwt (q : ℝ) (C A : Finset (I × I)) :=
    hflip q ^ A.card * hstay q ^ (C \ A).card

def H (q : ℝ) (E : Finset (I × I)) : Mat I := Matrix.diagonal (half q E)

def bond (q : ℝ) (u v : Bool) := if u=v then q else q⁻¹

theorem bond_square (q : ℝ) (hq : 0<q) (x y a b : Bool) :
    bond q x y * bond q (if a then !x else x) (if b then !y else y) =
      (if a=b then hflip q * (spin x * spin y) + hstay q else 1)^2 := by
  have hp : hflip q + hstay q=q := by unfold hflip hstay; ring
  have hn : -hflip q + hstay q=q⁻¹ := by unfold hflip hstay; ring
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [spin,bond,hp,hn,sq,inv_mul_cancel hq.ne',mul_inv_cancel hq.ne']

theorem half_pair (q : ℝ) (hq : 0<q) (E : Finset (I × I)) (x G : Config I) :
    half q E x * half q E (Tile148.flip G x) =
       ∏ e ∈ equalEdges E G, (hflip q*pair x e + hstay q) := by
  have side : 0 < ∏ e ∈ equalEdges E G, (hflip q*pair x e + hstay q) := by
    apply prod_pos
    intro e _
    have hp : hflip q + hstay q=q := by unfold hflip hstay; ring
    have hn : -hflip q + hstay q=q⁻¹ := by unfold hflip hstay; ring
    cases a : x e.1 <;> cases b : x e.2 <;>
      norm_num [pair,spin,a,b,hp,hn] <;> positivity
  have same : (half q E x * half q E (Tile148.flip G x))^2 =
      (∏ e ∈ equalEdges E G, (hflip q*pair x e + hstay q))^2 := by
    rw [mul_pow,half_square _ hq,half_square _ hq,boltzmann,boltzmann,
        ← prod_mul_distrib,equalEdges,prod_filter,←prod_pow]
    apply prod_congr rfl
    intro e _
    exact bond_square q hq (x e.1) (x e.2) (G e.1) (G e.2)
  have same_of_sq (a b : ℝ) (ha : 0<a) (hb : 0<b) (e : a^2=b^2) : a=b := by
    apply mul_right_cancel₀ (show a+b ≠ 0 by positivity)
    linear_combination e
  exact same_of_sq _ _ (mul_pos (half_pos q hq E x) (half_pos q hq E _)) side same

theorem h_expand (q : ℝ) (hq : 0<q) (E : Finset (I × I))
    (S : Finset I) (G : Config I) :
    H q E * word S G * H q E =
      ∑ A ∈ (equalEdges E G).powerset, hwt q (equalEdges E G) A • word (fire S A.toList) G := by
  ext x y
  rw [H,Matrix.mul_diagonal, Matrix.diagonal_mul,Matrix.sum_apply]
  by_cases h : Tile148.flip G x=y
  · subst y
    simp only [word,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,ite_true]
    rw [mul_right_comm, half_pair q hq,
      prod_add (fun e => hflip q*pair x e) (fun _ => hstay q),sum_mul]
    apply sum_congr rfl
    intro A _
    rw [chi_set,prod_mul_distrib,prod_const,prod_const]
    unfold hwt
    ring
  · simp [word,h]

#print axioms v_expand
#print axioms half_pair
#print axioms h_expand
end
end Mirror149
