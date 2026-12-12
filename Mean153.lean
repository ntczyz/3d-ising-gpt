import Tilt153
open Finset Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150 Fold151Rank Words151
open Bridge153 (order)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Disjoint153
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {s x y : ℝ} {M : Mat I} {f : Config I → Config I → ℝ}

theorem tilt_one (xp : 0<x) (yp : 0<y) (np : Positive M)
    (small : |s|≤1/2) (hf : ∀ i j, |f i j|≤1) (p : List (Config I)) :
    s*(law M y p*charge f plus p) - (log y-log x + 2*s^2)*(law M y p*span p) ≤
    law (tilt M s f) x p - law M y p := by
  let K := charge (fun i j => log (1+s*f i j)) plus p
  let B := K + (log x-log y)*span p
  have eq : law (tilt M s f) x p = law M y p * exp B := by
    have e : exp ((log x-log y)*span p) = x^p.length/y^p.length := by
      rw [span,sub_mul,exp_sub,mul_comm (log x),mul_comm (log y),←log_pow,←log_pow,
        exp_log (pow_pos xp _),exp_log (pow_pos yp _)]
    unfold law
    dsimp only [B,K]
    rw [tilt_exp M f small hf,exp_add,e]
    field_simp
    ring
  have low : s*charge f plus p - (log y-log x+2*s^2)*span p ≤ exp B - 1 := by
    have k := tilt_lower f small hf plus p
    have h := add_one_le_exp B
    dsimp only [B,K,span] at h ⊢
    linarith
  have nn : 0≤law M y p := mul_nonneg (pow_pos yp _).le (path_pos np _ _)
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left low nn]

def average (M : Mat I) (y : ℝ) (R : ℕ) (l : List I) (m : ℕ)
    (f : Config I → Config I → ℝ) :=
  total M y R l (m+1) (charge f plus) / total M y R l (m+1) span

theorem tilt_mean (xp : 0<x) (np : Positive M) (small : |s|≤1/2) (hf : ∀ i j, |f i j|≤1)
    {l : List I} {R : ℕ} (root : IsRoot M l R y) (m : ℕ)
    (test' : test R l (tilt M s f) x ≤ 1) :
    s*average M y R l m f ≤ log y-log x + 2*s^2 := by
  have nn : Positive (tilt M s f) := fun i j => mul_nonneg (np _ _) (tilt_pos small (hf i j)).le
  have top := pow_le_one (m+1) (nonnegative_test nn xp.le _ _) test'
  have upper : ∑ p ∈ pack plus (words R l) (m+1), law (tilt M s f) x p ≤ 1 :=
    (power_sum R l _ x (m+1)).symm.le.trans top
  have sum := sum_le_sum (s:=pack plus (words R l) (m+1))
    (fun p _ => tilt_one xp root.1 np small hf p)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,law_mass _ _ root.2] at sum
  have pos := span_pos np root.1 (Nat.succ_pos m) root.2
  rw [average,←mul_div_assoc,div_le_iff pos]
  exact sub_nonpos.mp (sum.trans (sub_nonpos.mpr upper))

def readRight (I : Type*) (f : Config J → Config J → ℝ)
    (x y : Config (I⊕J)) := f (x ∘ Sum.inr) (y ∘ Sum.inr)

variable {t q α : ℝ} {E : Finset (I × I)} {G : Finset (J × J)}
variable {h : Config J → ℝ} {u : List I} {w : List J} {n : ℕ}
theorem physical_mean (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (hu : ∀ i,i∈u) (hw : ∀ j,j∈w)
    (aux : IsRoot (T t q E) u (n+2) x)
    (joined : IsRoot (T t q (Bridge153.union E G)) (order u w) (n+2) y)
    (eig : PositivePair t q G α h)
    (f : Config J → Config J → ℝ) (hf : ∀ i j, |f i j|≤1)
    (zero : ∀ i, ∑ j,T t q G i j*h j*f i j=0) (m : ℕ) (small : |s|≤1/2) :
    s*average (T t q (Bridge153.union E G)) y (n+2) (order u w) m (readRight I f)
      ≤ log α-log (x/y) + 2*s^2 := by
  let M := T t q (Bridge153.union E G)
  have np : Positive M := fun i j => (entry_pos t q ht lt hq _ i j).le
  have ev := tilt_eigen (Y:=T t q G) (α:=α) (funext eig.eigen) f zero s
  have np' : Positive (tilt M s (readRight I f)) := fun i j =>
    mul_nonneg (np _ _) (tilt_pos small (hf _ _)).le
  have comp (i j : Config (I⊕J)) : tilt M s (readRight I f) i j =
      T t q E (i ∘ Sum.inl) (j ∘ Sum.inl) * tilt (T t q G) s f (i ∘ Sum.inr) (j ∘ Sum.inr) := by
    dsimp only [M,tilt,readRight]
    rw [Bridge153.tensor t q (zero_lt_one.trans_le hq),mul_assoc]
  have upper := scalar_upper np' eig.root eig.positive ev comp hu hw (recover ht lt hq hu aux)
  have k := tilt_mean (f:=readRight I f) (div_pos aux.1 eig.root) np small
    (fun _ _ => hf _ _) joined m upper
  rw [log_div aux.1.ne' eig.root.ne'] at k
  rw [log_div aux.1.ne' joined.1.ne']
  exact k.trans_eq (by ring)

#print axioms tilt_one
#print axioms tilt_mean
#print axioms physical_mean
end Disjoint153
