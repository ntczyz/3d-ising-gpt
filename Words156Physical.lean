import Words156
import Words155Physical
import Corner156

/-! Positivity and genuine Perron pairs for boundary-weighted corners. -/
open Finset Mirror150 Words155 Corner155 Corner156 Bridge155 Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Words156
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

theorem weighted_pair {w : X → ℝ} {H : Sq X}
    (wp : ∀ i,0<w i) (hp : ∀ i j,0<H i j) (hs : ∀ i j,H i j=H j i) :
    ∃ α h,Pair (fun i j => w i * H i j) h α := by
  let r (i : X) := Real.sqrt (w i)
  have rp (i : X) : 0<r i := Real.sqrt_pos.mpr (wp i)
  let A : Sq X := fun i j => r i * H i j * r j
  have ps (i j : X) : A i j=A j i := by
    dsimp only [A]
    rw [hs i j]
    ring
  have pp (i j : X) : 0<A i j := mul_pos (mul_pos (rp i) (hp i j)) (rp j)
  obtain ⟨α,v,ap,vp,_,e⟩ := Perron150.positive_pair A ps pp (Classical.arbitrary X)
  refine ⟨α,fun i => r i*v i,ap,fun i => mul_pos (rp i) (vp i),fun i => ?_⟩
  rw [mul_left_comm α,←e,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  have eq : r i^2=w i := Real.sq_sqrt (wp i).le
  dsimp only [A]
  rw [←eq]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {t a α β : ℝ}
local notation "U" => Config I

theorem wire_pos (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U)
    {n : ℕ} (x : Line U n) : 0<wire (plane t F) (V t) c x := by
  have ok := physical ht lt F
  exact prod_pos (fun _ _ => mul_pos (ok.d _) (ok.v _ _))

theorem square_pos (ht : 0<t) (lt : t<1) (F : Finset (I×I))
    (n : ℕ) (x y : Line U n) : 0<square (plane t F) (V t) n x y := by
  have ok := physical ht lt F
  exact sum_pos (fun _ _ => prod_pos (fun _ _ => prod_pos (fun _ _ =>
    mul_pos (mul_pos (ok.d _) (ok.v _ _)) (ok.v _ _)))) univ_nonempty

theorem dressed_pos (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U)
    (n : ℕ) (x y : Line U n) : 0<dressed t F c n x y :=
  mul_pos (wire_pos ht lt F c x) (square_pos ht lt F n x y)

theorem dressed_pair (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U)
    (n : ℕ) : ∃ α h,Pair (dressed t F c n) h α :=
  weighted_pair (wire_pos ht lt F c) (square_pos ht lt F n) (rect_swap _ _)

theorem dressed_compare (ht : 0<t) (lt : t<1) (F : Finset (I×I))
    (c b : U) (n : ℕ) {h v : Line U n → ℝ}
    (u : Pair (dressed t F c n) h α) (w : Pair (dressed t F b n) v β)
    (le : ∀ k : ℕ,1≤k → Matrix.trace (dressed t F b n ^ k) ≤
      a^k*Matrix.trace (dressed t F c n ^ k)) : β ≤ a*α := by
  have p := dressed_pos ht lt F c n
  have q := dressed_pos ht lt F b n
  have l := le 1 le_rfl
  simp only [pow_one] at l
  have pt : 0<Matrix.trace (dressed t F c n) :=
    sum_pos (fun i _ => p i i) univ_nonempty
  have qt : 0<Matrix.trace (dressed t F b n) :=
    sum_pos (fun i _ => q i i) univ_nonempty
  exact compare p q u w (pos_of_mul_pos_left (qt.trans_le l) pt.le) le

theorem checker (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (b : U) (n : ℕ)
    {h v : Line U n → ℝ}
    (u : Pair (dressed t F (fun _ => false) n) h α)
    (w : Pair (dressed t F (Tile148.flip b (fun _ => false)) n) v β)
    (le : ∀ k : ℕ,1≤k → Matrix.trace (dressed t F (Tile148.flip b (fun _ => false)) n ^ k)
      ≤ Matrix.trace (dressed t F (fun _ => false) n ^ k)) : β ≤ α := by
  have e := dressed_compare (a:=1) ht lt F _ _ n u w (by simpa using le)
  simpa using e

#print axioms weighted_pair
#print axioms dressed_pos
#print axioms dressed_pair
#print axioms dressed_compare
#print axioms checker
end Words156
