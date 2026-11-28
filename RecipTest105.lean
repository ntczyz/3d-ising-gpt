import FieldRank105
import LogSplit105
namespace RecipTest105
open BigOperators Filter
noncomputable section

def qterm (j n : ℕ) : ℚ := ((j:ℚ)^n/(n.factorial:ℚ))^2
def s (j : ℕ) : ℚ := ∑ n∈Finset.range 20,qterm j n
def u (j : ℕ) : ℚ := s j+2*qterm j 20
def lo (j : ℕ) : ℚ := 100^j/(u j)^2
def hi (j : ℕ) : ℚ := 100^j/(s j)^2
def mass (j : ℕ) := ∑' n : ℕ,(CutBessel104.atom j n)^2
def obs (j : ℕ) : ℝ := 100^j/RealGram104.value j
def plus {R : Type*} [CommRing R] (v : ℕ → R) := v 1*v 3*v 5+2*v 2*v 3*v 4
def minus {R : Type*} [CommRing R] (v : ℕ → R) := v 1*v 4*v 4+v 5*v 2*v 2+v 3*v 3*v 3

theorem arithmetic : minus hi < plus lo := by
  norm_num [minus,plus,hi,lo,u,s,qterm,Finset.sum_range_succ,Nat.factorial]

theorem cut (j : ℕ) (hj : j≤5) : (s j:ℝ)≤mass j ∧ mass j≤(u j:ℝ) := by
  let a := fun n => CutBessel104.atom (j:ℝ) n
  have rt (n : ℕ) : ((qterm j n):ℝ)=a n^2 := by
    dsimp [qterm,a,CutBessel104.atom]; push_cast; rfl
  have ss : (s j:ℝ) = ∑ n∈Finset.range 20,a n^2 := by
    unfold s; push_cast; simp only [rt]
  have uu : (u j:ℝ)=(s j:ℝ)+2*(a 20)^2 := by unfold u; push_cast; rw [rt]
  have step (n : ℕ) : a (n+20+1)^2 ≤ a (n+20)^2*(1/2) := by
    have r : a (n+20+1)=a (n+20)*((j:ℝ)/((n:ℝ)+21)) := by
      dsimp [a,CutBessel104.atom]
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_add,Nat.cast_ofNat]
      field_simp; ring_nf; simp
    rw [r,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have p : (0:ℝ)<n+21 := by positivity
    have v : (j:ℝ)/((n:ℝ)+21)≤1/2 := by
      apply (div_le_iff p).2
      have jj : (j:ℝ)≤5 := by exact_mod_cast hj
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have v0 : 0≤(j:ℝ)/((n:ℝ)+21) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr v) (show 0≤1/2+(j:ℝ)/(n+21) by linarith)]
  have cap (n : ℕ) : a (n+20)^2≤a 20^2*(1/2)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+20=n+20+1 by omega,pow_succ (1/2:ℝ) n,←mul_assoc]
      exact (step n).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have geo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (a 20^2)
  have summ := (summable_nat_add_iff 20).mpr (RealGram104.atoms (j:ℝ))
  have tail := tsum_le_tsum cap summ geo
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)] at tail
  norm_num at tail
  have hm := sum_add_tsum_nat_add 20 (RealGram104.atoms (j:ℝ))
  change (∑ n∈Finset.range 20,a n^2)+(∑' n : ℕ,a (n+20)^2)=mass j at hm
  rw [uu,ss]
  have ne := tsum_nonneg (fun n => sq_nonneg (a (n+20)))
  constructor <;> linarith

theorem enclosure (j : ℕ) (hj : j≤5) : (lo j:ℝ)≤obs j ∧ obs j≤(hi j:ℝ) := by
  obtain ⟨l,r⟩ := cut j hj
  have spos : (0:ℝ)<(s j:ℝ) := by
    have h := Finset.single_le_sum (s:=Finset.range 20) (f:=qterm j)
      (fun n _ => sq_nonneg _) (show 0∈Finset.range 20 by decide)
    have h' : (1:ℚ)≤s j := by simpa [qterm,s] using h
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ)<1) h'
  have mpos := spos.trans_le l
  change ((lo j):ℝ)≤100^j/(mass j)^2 ∧ 100^j/(mass j)^2≤((hi j):ℝ)
  simp only [lo,hi,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  exact ⟨div_le_div_of_nonneg_left (by positivity) (pow_pos mpos _) (pow_le_pow_left mpos.le r _),
    div_le_div_of_nonneg_left (by positivity) (pow_pos spos _) (pow_le_pow_left spos.le l _)⟩

theorem monotone {f g : ℕ → ℝ} (h : ∀ i,i≤5 → f i≤g i) (non : ∀ i,0≤f i) :
    plus f≤plus g ∧ minus f≤minus g := by
  have g0 (i : ℕ) (hh : i≤5) := (non i).trans (h i hh)
  have := g0 1 (by decide)
  have := g0 2 (by decide)
  have := g0 3 (by decide)
  have := g0 4 (by decide)
  have := g0 5 (by decide)
  constructor <;> simp only [plus,minus] <;>
    gcongr <;> first | exact h _ (by decide) | exact non _ | exact g0 _ (by decide) | positivity

theorem actual : minus obs < plus obs := by
  have pos (i : ℕ) : 0≤obs i := by unfold obs RealGram104.value; positivity
  have left := (monotone (fun i h => (enclosure i h).2) pos).2
  have low (i : ℕ) : 0≤((lo i):ℝ) := by unfold lo; positivity
  have right := (monotone (fun i h => (enclosure i h).1) low).1
  have strict : minus (fun i => ((hi i):ℝ)) < plus (fun i => ((lo i):ℝ)) := by
    dsimp [minus,plus]; exact_mod_cast arithmetic
  exact left.trans_lt (strict.trans_le right)

theorem affine (A B q : ℝ) : let v := fun i : ℕ => (A+B*i)*q^i
    plus v=minus v := by norm_num [plus,minus]; ring

end
end RecipTest105



