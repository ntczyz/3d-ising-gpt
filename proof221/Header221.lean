import Sweep221
set_option autoImplicit false
namespace Interval221
open Filter

def addRoot (S : ℝ→Prop) (r p z : ℝ) := ∃x,S x ∧ z=P (r*x) p
def fine (S : ℝ→Prop) (c : ℝ) :=
  ∃a b δ:ℝ,0≤a ∧ a<b ∧ b≤1/2 ∧ Grid S δ a b ∧ δ≤c*(b-a)/9

theorem header {S : ℝ→Prop} {r p c e : ℝ} (h : loose S e)
    (k : e≤c/18) (hc : 0<c) (u : 0<r) (v : r≤1/5) (j : 0≤p) (m : p≤1/5) :
    fine (addRoot S r p) c := by
  obtain ⟨a,b,δ,l,o,b1,g,s⟩ := h
  have ra := mul_nonneg u.le l
  have rb := mul_nonneg u.le (le_trans l o.le)
  have r1 := mul_le_of_le_one_right u.le b1
  have y := mul_lt_mul_of_pos_left o u
  have f := third _ _ _ ra y.le (by linarith) j m
  have w : P (r*a) p < P (r*b) p := P_strict _ _ _ ra y (by linarith) j (by linarith)
  refine ⟨_,_,r*δ,P_pos _ _ ra j,w,le_trans (P_limit _ _ rb j) (by linarith),?_,?_⟩
  · apply g.map (fun x=>P (r*x) p) _ r u.le
    · exact fun x _ _ z=>⟨x,z,rfl⟩
    intro x y i z d
    have r0 := mul_nonneg u.le (le_trans l i)
    have re := mul_le_mul_of_nonneg_left z u.le
    have rr := le_trans (mul_le_mul_of_nonneg_left d u.le) r1
    obtain ⟨_,s1,s2⟩ := P_gain _ _ _ r0 re (by linarith) j (by linarith)
    rw [mul_sub]
    exact ⟨s2,s1⟩
  · have t := le_trans s (mul_le_mul_of_nonneg_right k (sub_nonneg.mpr o.le))
    have z := mul_le_mul_of_nonneg_left t u.le
    have i := mul_le_mul_of_nonneg_left f.1 hc.le
    have b0 := mul_pos hc (sub_pos.mpr y)
    linarith only [z,i,b0]

theorem enough (c : ℝ) (p : 0<c) : ∃n:ℕ,∀h≥n,(1/2:ℝ)^h ≤ c/18 := by
  obtain ⟨n,q⟩ := exists_pow_lt_of_lt_one (show 0<c/18 by positivity)
    (show (1/2:ℝ)<1 by norm_num)
  exact ⟨n,fun h k=>le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) k) q.le⟩

theorem finalBank (S : ℝ→Prop) (c : ℝ) (p : 0<c) (h : loose S 1) :
    ∃n:ℕ,∀l:List ℝ,n≤l.length → (∀r∈l,0<r∧r≤1/10) →
    ∀ (r q : ℝ), (0 < r) → (r ≤ 1/5) → (0 ≤ q) → (q ≤ 1/5) → fine (addRoot (grown S l) r q) c := by
  obtain ⟨n,k⟩ := enough _ p
  exact ⟨n,fun l hl w _ _ t u v y=>header (repeatedHalves l w h) (k _ hl) p t u v y⟩

#print axioms header
#print axioms enough
#print axioms finalBank
end Interval221
