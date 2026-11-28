import LineMemory101
import FourFunctions102
import WordMass102

noncomputable section
namespace PathSum102
open LineMemory101 (Table)
open FourFunctions102 (Cube total)

def field (h : ℝ) (x : Bool) := if x then Real.exp (-h) else Real.exp h
def bond (K : ℝ) (x y : Bool) := if x=y then Real.exp K else Real.exp (-K)
def fields (n : ℕ) := Fin (n+1) → ℝ

/-- The Boolean tuple holds the n spins preceding the final spin y. -/
def weight (K : ℝ) : (n : ℕ) → fields n → Bool → Bool → Cube n → ℝ
  | 0,h,x,y,_ => if x=y then field (h 0) y else 0
  | n+1,h,x,y,s =>
      weight K n (fun j => h j.castSucc) x s.1 s.2 * bond K s.1 y * field (h (Fin.last _)) y

def partition (K : ℝ) (n : ℕ) (h : fields n) (x y : Bool) :=
  total n (weight K n h x y)

theorem linear (n : ℕ) (a b : Cube n → ℝ) (c d : ℝ) :
    total n (fun x => a x*c+b x*d)=total n a*c+total n b*d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n _ = total n _*c+total n _*d
    rw [← ih]
    congr 1
    funext x
    ring

theorem partition_step (K : ℝ) (n : ℕ) (h : fields (n+1)) (x y : Bool) :
    partition K (n+1) h x y =
      (partition K n (fun j => h j.castSucc) x false*bond K false y +
       partition K n (fun j => h j.castSucc) x true*bond K true y)*field (h (Fin.last _)) y := by
  simp only [partition,total,weight,mul_assoc]
  rw [linear]
  ring

def table (K : ℝ) (n : ℕ) (h : fields n) : Table ℝ :=
  ⟨partition K n h false false,partition K n h false true,
   partition K n h true false,partition K n h true true⟩

theorem det_path (K : ℝ) (n : ℕ) (h : fields n) :
    LineMemory101.det (table K n h)=(Real.exp K^2-Real.exp (-K)^2)^n := by
  induction n with
  | zero =>
    simp [LineMemory101.det,table,partition,total,weight,field,←Real.exp_add]
  | succ n ih =>
    have unit (t : ℝ) : Real.exp t*Real.exp (-t)=1 := by simp [←Real.exp_add]
    have step : table K (n+1) h = LineMemory101.append (table K n (fun j => h j.castSucc))
        (Real.exp K) (Real.exp (-K)) (Real.exp (h (Fin.last _))) (Real.exp (-h (Fin.last _))) := by
      simp [table,partition_step,LineMemory101.append,bond,field]
    rw [step,LineMemory101.determinant_step _ _ _ _ _ (unit _),ih,pow_succ _ n]

theorem micros_bound (K : ℝ) (hk : 0≤K) (n : ℕ) (h : fields n)
    (bounded : ∀ j, |h j|≤6*K) (x y : Bool) (s : Cube n) :
    0≤weight K n h x y s ∧ weight K n h x y s ≤ Real.exp (6*K)*(Real.exp (7*K))^n := by
  have fb (t : ℝ) (ht : |t|≤6*K) (b : Bool) :
      0≤field t b ∧ field t b≤Real.exp (6*K) := by
    cases b <;> simp [field,Real.exp_le_exp, (abs_le.mp ht).2, neg_le.mpr (abs_le.mp ht).1,
      Real.exp_nonneg]
  have bb (a b : Bool) : 0≤bond K a b ∧ bond K a b≤Real.exp K := by
    simp only [bond]; split_ifs <;> simp [Real.exp_nonneg,Real.exp_le_exp,neg_le_self hk]
  induction n generalizing x y with
  | zero =>
    simp only [weight,pow_zero,mul_one]
    split_ifs
    · exact fb _ (bounded _) _
    · exact ⟨le_rfl,Real.exp_nonneg _⟩
  | succ n ih =>
    obtain ⟨hp,hp'⟩ := ih (fun j => h j.castSucc) (fun j => bounded _) x s.1 s.2
    obtain ⟨hb,hb'⟩ := bb s.1 y
    obtain ⟨hf,hf'⟩ := fb _ (bounded (Fin.last _)) y
    have one := mul_le_mul hp' hb' hb (hp.trans hp')
    have two := mul_le_mul one hf' hf ((mul_nonneg hp hb).trans one)
    refine ⟨mul_nonneg (mul_nonneg hp hb) hf,?_⟩
    have ex : Real.exp K*Real.exp (6*K)=Real.exp (7*K) := by rw [←Real.exp_add]; congr 1; ring
    simpa only [weight,mul_assoc,ex,pow_succ _ n] using two

theorem cell_bound (K : ℝ) (hk : 0≤K) (n : ℕ) (h : fields n)
    (bounded : ∀ j, |h j|≤6*K) (x y : Bool) :
    partition K n h x y ≤ 2^n*(Real.exp (6*K)*(Real.exp (7*K))^n) :=
  WordMass102.bound_total _ _ _ (fun s => (micros_bound _ hk _ h bounded x y s).2)

end PathSum102
