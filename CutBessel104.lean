import Mathlib.Topology.Instances.ENNReal
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CutBessel104
open BigOperators ENNReal
noncomputable section

abbrev Levels := (n : ℕ) × Fin (n+1) × Fin (n+1)
abbrev Sectors := ℤ × ℕ × ℕ
def fromSector (p : Sectors) : Levels :=
  let d := p.1
  let k := p.2.1
  let l := p.2.2
  ⟨k+l+d.toNat+(-d).toNat,⟨k+d.toNat,by omega⟩,⟨k+(-d).toNat,by omega⟩⟩
def toSector (p : Levels) : Sectors :=
  let a := p.2.1.val
  let b := p.2.2.val
  ( (a:ℤ)-(b:ℤ), min a b, min (p.1-a) (p.1-b))

private theorem nat_sub (a b : ℕ) : ((a:ℤ)-b).toNat=a-b := by
  by_cases h : b≤a
  · rw [←Nat.cast_sub h]; rfl
  · rw [Int.toNat_of_nonpos (by omega)]; omega

private theorem levels_ext (p q : Levels) (hn : p.1=q.1) (ha : p.2.1.val=q.2.1.val)
    (hb : p.2.2.val=q.2.2.val) : p=q := by
  rcases p with ⟨n,a,b⟩
  rcases q with ⟨m,c,d⟩
  dsimp only at hn ha hb
  subst m
  rw [Fin.ext ha,Fin.ext hb]

def cut : Sectors ≃ Levels where
  toFun := fromSector
  invFun := toSector
  left_inv := by
    rintro ⟨d,k,l⟩
    cases d with
    | ofNat n => simp [fromSector,toSector]; omega
    | negSucc n =>
      have hn : (-1 + -(n:ℤ)).toNat=0 := Int.toNat_of_nonpos (by omega)
      simp [fromSector,toSector,Int.negSucc_eq,hn]; omega
  right_inv := by
    rintro ⟨n,a,b⟩
    have ha := a.isLt
    have hb := b.isLt
    have e1 : ((a.val:ℤ)-b.val).toNat = a.val-b.val := nat_sub _ _
    have e2 : (-((a.val:ℤ)-b.val)).toNat = b.val-a.val := by rw [neg_sub,nat_sub]
    apply levels_ext <;> simp only [fromSector,toSector,e1,e2] <;> omega

def convolution (f g : ℕ → ℝ≥0∞) (n : ℕ) :=
  ∑ a : Fin (n+1), f a * g (n-a.val)
def mode (f : ℕ → ℝ≥0∞) (d : ℤ) :=
  ∑' k : ℕ, f (k+d.toNat) * f (k+(-d).toNat)

theorem cut_gram (f g : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (convolution f g n)^2 = ∑' d : ℤ, mode f d*mode g d := by
  let w (p : Levels) :=
    (f p.2.1 * g (p.1-p.2.1.val)) * (f p.2.2 * g (p.1-p.2.2.val))
  have left : (∑' n : ℕ, (convolution f g n)^2) = ∑' p, w p := by
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro n
    simp only [convolution,pow_two,Finset.sum_mul,Finset.mul_sum,w,ENNReal.tsum_prod',
      tsum_fintype,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [left,←cut.tsum_eq w,ENNReal.tsum_prod']
  apply tsum_congr
  intro d
  rw [ENNReal.tsum_prod']
  simp only [cut,Equiv.coe_fn_mk,fromSector,w]
  have eq (k l : ℕ) :
      (f (k+d.toNat)*g (k+l+d.toNat+(-d).toNat-(k+d.toNat)))*
        (f (k+(-d).toNat)*g (k+l+d.toNat+(-d).toNat-(k+(-d).toNat))) =
      (f (k+d.toNat)*f (k+(-d).toNat))*(g (l+d.toNat)*g (l+(-d).toNat)) := by
    rw [show k+l+d.toNat+(-d).toNat-(k+d.toNat)=l+(-d).toNat by omega,
      show k+l+d.toNat+(-d).toNat-(k+(-d).toNat)=l+d.toNat by omega]
    ac_rfl
  change (∑' k : ℕ, ∑' l : ℕ, _) = _

  simp_rw [eq]
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,mode]

def atom (x : ℝ) (n : ℕ) := x^n/(Nat.factorial n:ℝ)
def coeff (x : ℝ) (n : ℕ) := ENNReal.ofReal (atom x n)

theorem binom_coeff (x y : ℝ) (n : ℕ) :
    ∑ i : Fin (n+1), atom x i * atom y (n-i.val) = atom (x+y) n := by
  unfold atom
  rw [Fin.sum_univ_eq_sum_range (fun i => x^i/(Nat.factorial i:ℝ)*(y^(n-i)/(Nat.factorial (n-i):ℝ)))]
  rw [add_pow,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.choose_mul_factorial_mul_factorial (show i≤n from Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hr : (n.choose i:ℝ)*i.factorial*(n-i).factorial=n.factorial := by exact_mod_cast h
  field_simp
  rw [←hr]; ring

theorem time_add (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (n : ℕ) :
    convolution (coeff x) (coeff y) n=coeff (x+y) n := by
  unfold convolution coeff
  rw [←binom_coeff]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by unfold atom; positivity)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul (by unfold atom; positivity)]

theorem bessel_add (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    ∑' n : ℕ, coeff (x+y) n ^ 2 = ∑' d : ℤ, mode (coeff x) d * mode (coeff y) d := by
  simpa only [time_add x y hx hy] using cut_gram (coeff x) (coeff y)

def profile (x : ℝ) (p : ℤ × ℤ) := mode (coeff x) p.1*mode (coeff x) p.2

theorem planar_gram (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    (∑' n : ℕ, coeff (x+y) n ^ 2)^2 = ∑' p : ℤ × ℤ, profile x p*profile y p := by
  rw [bessel_add x y hx hy,pow_two,ENNReal.tsum_prod']
  unfold profile
  simp only
  conv_rhs =>
    enter [1,a,1,b]
    rw [show mode (coeff x) a*mode (coeff x) b*(mode (coeff y) a*mode (coeff y) b) =
      (mode (coeff x) a*mode (coeff y) a)*(mode (coeff x) b*mode (coeff y) b) by ac_rfl]
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

end
end CutBessel104


