import Bridge152Bound
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Words151Rank Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

def limit (R k : ℕ) (l : List I) := (k+1)*R^l.length

def prob (M : Mat I) (z : ℝ) (R k : ℕ) (l : List I) (m : ℕ) (x : States m I) :=
  if good l R (k+1) x then law M z (track x) / total M z R l (k+1) span else 0

def pooled (F : Test I) := read (fun m x => ∑ s, F m s x)

theorem prob_nonneg {M : Mat I} {z : ℝ} {R : ℕ} {l : List I}
    (nn : Positive M) (root : IsRoot M l R z) (k m : ℕ) (x : States m I) :
    0 ≤ prob M z R k l m x := by
  rw [prob]
  split
  · exact div_nonneg (mul_nonneg (pow_nonneg root.1.le _) (path_pos nn _ _))
      (span_pos nn root.1 (Nat.succ_pos k) root.2).le
  exact le_rfl

theorem expectation (M : Mat I) (z : ℝ) (R k : ℕ) (l : List I) (F : Test I) :
    average M z R l k (pooled F) =
      ∑ m ∈ range (limit R k l), ∑ s, ∑ x, prob M z R k l m x * F m s x := by
  have len (p : Path I) (hp : p ∈ pack plus (words R l) (k+1)) :
      1≤p.length ∧ p.length≤limit R k l := by
    obtain ⟨a,c⟩ := pack_bound R l _ _ hp
    exact ⟨by omega,c⟩
  unfold average
  conv_lhs =>
    lhs
    rw [total,by_length _ _ _ len]
  rw [sum_div]
  apply sum_congr rfl
  intro m _
  rw [←fixed_sum]
  conv_rhs => rw [sum_comm]
  simp only [pooled,read_track,kept,sum_filter,sum_div,←mul_sum,prob]
  apply sum_congr rfl
  intro x _
  split <;> simp [div_mul_eq_mul_div]

theorem normalized {M : Mat I} {z : ℝ} {R : ℕ} {l : List I}
    (nn : Positive M) (root : IsRoot M l R z) (k : ℕ) :
    (∑ m ∈ range (limit R k l), ∑ _s : Fin (m+1), ∑ x, prob M z R k l m x) = 1 := by
  let F : Test I := fun _ _ _ => 1
  have e (p : Path I) (h : p ∈ pack plus (words R l) (k+1)) :
      pooled F p=span p := by
    have u := (pack_bound R l (k+1) p h).1
    simp only [pooled,read,F,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,span]
    rw [Nat.sub_add_cancel (by omega)]
  have eq : total M z R l (k+1) (pooled F)=total M z R l (k+1) span :=
    sum_congr rfl (fun w hw => congrArg (fun y => law M z w * y) (e w hw))
  have p := span_pos nn root.1 (Nat.succ_pos k) root.2
  have h := expectation M z R k l F
  rw [average,eq,div_self p.ne'] at h
  simpa only [F,mul_one] using h.symm

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J]

def update (G : Graph S J) (C : Finset S) (x y : Config S) :=
  localMean G C (fun z => if z=y then 1 else 0) x

theorem update_nonneg (G : Graph S J) (C : Finset S) (x y : Config S) :
    0 ≤ update G C x y := by
  refine div_nonneg (sum_nonneg ?_) (Zpos G C x).le
  intro s _
  apply mul_nonneg (Wpos _ _).le
  dsimp only
  split <;> norm_num

theorem update_action (G : Graph S J) (C : Finset S) (x : Config S) (f : Config S → ℝ) :
    ∑ y, update G C x y * f y = localMean G C f x := by
  simp only [update,localMean,div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [sum_comm]
  simp [ite_mul,mul_ite]

theorem update_one (G : Graph S J) (C : Finset S) (x : Config S) :
    ∑ y, update G C x y = 1 := by
  have h := update_action G C x (fun _ => 1)
  simpa only [mul_one,localMean,div_self (Zpos G C x).ne'] using h

def after (G : Graph S J) (C : Finset S) (p : Config S → ℝ) (y : Config S) :=
  ∑ x, p x * update G C x y

theorem after_action (G : Graph S J) (C : Finset S) (p f : Config S → ℝ) :
    ∑ y, after G C p y * f y = ∑ x, p x * localMean G C f x := by
  simp only [after,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,update_action]

theorem after_mass (G : Graph S J) (C : Finset S) (p : Config S → ℝ) :
    ∑ y, after G C p y = ∑ x, p x := by
  unfold after
  rw [sum_comm]
  simp only [←mul_sum,update_one,mul_one]

#print axioms expectation
#print axioms normalized
#print axioms update_action
#print axioms after_mass
end Bridge152
