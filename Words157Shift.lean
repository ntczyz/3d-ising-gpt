import Words157
noncomputable section
namespace Words157

def evalN : List ℕ → ℝ → ℝ
  | [],_ => 0
  | h::t,x => h+x*evalN t x

def positiveTail : List ℕ :=
  [794472,134419036,948929152,4565924712,17735173496,58805462960,170878661016,441693305480,1025325050964,2151761236698,4102448222368,7132349414810,11340409008198,16528130933614,22120158241454,27221034845308,30831157199620,32159571858168,30902376279538,27354323924915,22298294227645,16728416323651,11538900312165,7308777420387,4244086521385,2254756627993,1093238173160,482316209103,192927509037,69668433939,22595189747,6540715077,1677106599,377348993,73629072,12271512,1712304,194580,17296,1128,48,1]

def negativeHead : List ℕ := [56,1344,15888,123280,687912,2783616,7117712]

theorem shifted (x : ℝ) :
    residual (1+x)=x^7*evalN positiveTail x-evalN negativeHead x := by
  unfold residual positiveTail negativeHead
  simp only [evalN]
  ring

theorem evalN_nn (l : List ℕ) {x : ℝ} (h : 0≤x) : 0≤evalN l x := by
  induction l with
  | nil => exact le_rfl
  | cons k t ih =>
    rw [evalN]
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg h ih)

theorem evalN_mono (l : List ℕ) {x y : ℝ} (h : 0≤x) (e : x≤y) :
    evalN l x ≤ evalN l y := by
  induction l with
  | nil => exact le_rfl
  | cons k t ih =>
    rw [evalN,evalN]
    exact add_le_add_left (mul_le_mul e ih (evalN_nn _ h) (h.trans e)) _

theorem weighted_mono (l : List ℕ) {x y : ℝ} (h : 0<x) (e : x<y) :
    x^l.length * evalN l y ≤ y^l.length * evalN l x := by
  induction l with
  | nil => simp [evalN]
  | cons k t ih =>
    rw [evalN,evalN,List.length_cons,mul_add,mul_add]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left h.le e.le _) (Nat.cast_nonneg _)
    · rw [pow_succ,pow_succ]
      have yp := h.trans e
      convert mul_le_mul_of_nonneg_left ih (mul_pos h yp).le using 1 <;> ring

#print axioms shifted
end Words157
