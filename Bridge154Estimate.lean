import Bridge154Retreat
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank Disjoint153 IsingPair150
open Pauli149 (Mat plus T compatible)
open Bridge153 (order)
noncomputable section
namespace Bridge154
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "W" => Config J

def estimate (t q : ℝ) (G : Finset (J × J)) (w : List J) (n m : ℕ) (y : ℝ)
    (d : ℕ) (F : List W → ℝ) :=
  localMean (T t q (Bridge153.union (dots m) G)) y (n+2) (order (List.finRange m) w) d
    (rightPath (Fin m) F)

variable {t q x y a : ℝ} {G : Finset (J × J)} {h : Config J → ℝ} {w : List J}
variable {n m k d : ℕ}

theorem peel_error (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    (p : Pair t q G w n (2*k) x y) (eig : PositivePair t q G a h)
    (F : List W → ℝ) (hf : ∀ l,|F l|≤1) (pre : Pref (d+2) F) :
    let P := transition (T t q G) a h
    |estimate t q G w n (2*k) y (d+1) F - estimate t q G w n (2*k) y d (retreat P F)| ≤
      coeff q D n * theta q D n ^ k := by
  let P := transition (T t q G) a h
  let U := PrefixRoot152.allowance q D n (2*k)
  let s := theta q D n ^ k / 2
  let M := T t q (Bridge153.union (dots (2*k)) G)
  let l := order (List.finRange (2*k)) w
  let f := residual (rightPath (Fin (2*k)) F) (rightPath (Fin (2*k)) (retreat P F))
  have hp : Positive M := fun i j => (entry_pos _ _ ht lt hq _ i j).le
  have pre' := retreat_pref P pre
  let costAt := fun v => single M y (n+2) l (tally f v plus)/single M y (n+2) l span
  obtain ⟨hs,hsm,bd⟩ := calibration hq D n k
  have sp : 0<s := hs
  have sm : s≤1/2 := hsm
  have h0 := (rate ht lt hq hc D hg nw hw p eig).2
  have step (v) (z : ℝ) (hz : |z| ≤ 1/2) : z*costAt v ≤ U + 2*z^2 := by
    have b := physical_adaptive ht lt hq List.mem_finRange p.1 p.2 eig
      (residual_bound _ (genuine ht lt hq hc eig) hf)
      (residual_center _ eig F) hz v
    exact b.trans (add_le_add_right h0 _)
  have single_error (v) : |costAt v| ≤ (U+2*s^2) / s := by
    have e := step v s (by rwa [abs_of_pos sp])
    have e' := step v (-s) (by rwa [abs_neg,abs_of_pos sp])
    rw [le_div_iff sp,←abs_of_pos sp,←abs_mul,abs_of_pos sp]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  dsimp only [estimate]
  rw [peel p.2.2 (right_pref _ pre) (right_pref _ pre'),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (reach_bound (n:=d+1) hp p.2 single_error) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [←mul_div_assoc]
  exact bd

theorem look_first {F : List W → ℝ} (pre : Pref 1 F)
    (i : W) (p q : List W) :
    look F p q = charge (fun _ j => F [j]) i p := by
  induction p generalizing i with
  | nil => rfl
  | cons j p ih =>
    rw [look,charge,ih j,show F (j::(p++q))=F [j] from pre [j] (p++q) le_rfl]

theorem first_mean {F : List W → ℝ} (pre : Pref 1 F) :
    estimate t q G w n m y 0 F = report t q G w n m y (fun _ j => F [j]) := by
  simp only [estimate,localMean,raw,reach,pack,sum_singleton,law,List.length_nil,pow_zero,
    productPath,one_mul]
  rw [single_eq,single_eq]
  have e := fun p => look_first (right_pref (Fin m) pre) plus p []
  simp only [e]
  rfl

theorem estimate_bound (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    (p : Pair t q G w n (2*k) x y) (eig : PositivePair t q G a h)
    (F : List W → ℝ) (hf : ∀ l,|F l|≤1) (pre : Pref (d+1) F) :
    let P := transition (T t q G) a h
    |estimate t q G w n (2*k) y d F - avg (square h) (ahead P d F)| ≤
      edgeError q D n (Fintype.card J) k + d * (coeff q D n * theta q D n ^ k) := by
  let P := transition (T t q G) a h
  dsimp only
  induction d generalizing F with
  | zero =>
    have e := read_edge ht lt hq hc D hg nw hw p eig (fun _ j => F [j]) (fun _ _ => hf _)
    have ph : joint (T t q G) a h (fun _ j => F [j]) = avg (square h) (ahead P 0 F) := by
      rw [←joint_value eig]
      simp only [avg,row,←sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [←mul_assoc,←sum_mul,kernel_invariant eig]
      rfl
    dsimp only [P] at ph
    rw [first_mean pre,Nat.cast_zero,zero_mul,add_zero,←ph]
    exact e
  | succ d ih =>
    have step := peel_error ht lt hq hc D hg nw hw p eig F hf pre
    have recb := ih (retreat P F) (retreat_bound (genuine ht lt hq hc eig) hf)
      (retreat_pref P pre)
    rw [true_retreat eig,Nat.cast_succ]
    dsimp only at step recb
    exact (abs_sub_le _ (estimate t q G w n (2*k) y d (retreat P F)) _).trans ((add_le_add step recb).trans_eq (by ring))

#print axioms peel_error
#print axioms first_mean
#print axioms estimate_bound
end Bridge154
