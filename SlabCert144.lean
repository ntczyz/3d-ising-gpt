import Lean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SlabCert144
open scoped BigOperators

/-- Import only a literal string of proposed weights. Adjacency is rebuilt below. -/
elab "slabWeights% " name:str : term => do
  let file := System.FilePath.mk (← Lean.MonadLog.getFileName)
  let root := file.parent.getD "."
  Lean.mkStrLit <$> IO.FS.readFile (root / name.getString)

def sevenData : String := slabWeights% "SlabCert144-weights.hex"
def sixData : String := slabWeights% "SlabCert144-six.hex"

def hex6 (s : ByteArray) (i : ℕ) : ℕ := Id.run do
  let mut n := 0
  for j in [:6] do
    let b := (s.get! (i+j)).toNat
    n := n*16 + (if b < 58 then b-48 else b-87)
  return n

/-- Input direction codes +x,-x,+y,-y,+z,-z; use the 16 slab symmetries
only to fill guessed weights. No quotient adjacency is trusted. -/
def transform (g k : ℕ) : ℕ :=
  let axis := k/2
  let dest := if g/8=1 && axis<2 then 1-axis else axis
  let flip := (g/2^dest)%2
  2*dest + ((k%2 + flip)%2)

def transformWord (m g word : ℕ) : ℕ := Id.run do
  let mut n := word
  let mut result := 0
  let mut place := 1
  for _ in [:m] do
    result := result + place * transform g (n%6)
    place := place*6
    n := n/6
  return result

def weights (packed : String) (width memory : ℕ) : Array ℕ := Id.run do
  let s := packed.toUTF8
  let base := 6^memory
  let mut q := Array.mkArray (width*base) 0
  for i in [:s.size/12] do
    let key := hex6 s (12*i)
    let weight := hex6 s (12*i+6)
    for g in [:16] do
      let z := key/base
      let h := if (g/4)%2=1 then width-1-z else z
      let dst := h*base + transformWord memory g (key%base)
      q := q.set! dst weight
  return q

structure Site where
  x : Int
  y : Int
  z : Int
  deriving BEq, Inhabited

def move (p : Site) : ℕ → Site
  | 0 => {p with x := p.x+1}
  | 1 => {p with x := p.x-1}
  | 2 => {p with y := p.y+1}
  | 3 => {p with y := p.y-1}
  | 4 => {p with z := p.z+1}
  | _ => {p with z := p.z-1}

def allowed (width : ℕ) (seen : List Site) (v : Site) : Bool :=
  0 ≤ v.z && v.z < (width:Int) && !seen.contains v

/-- Prefix is enumerated using physical coordinates with exact integer equality. -/
structure Prefix where
  root : Site
  now : Site
  seen : List Site
  word : ℕ

def step (p : Prefix) (k : ℕ) : Prefix :=
  let dst := move p.now k
  ⟨p.root,dst,dst::p.seen,6*p.word+k⟩

/-- Positive integer row inequality, with every legal next step regenerated. -/
def row (width memory num den qmin : ℕ) (q : Array ℕ) (p : Prefix) : Bool :=
  let tailBase := 6^(memory-1)
  let base := 6*tailBase
  let here := q[p.root.z.toNat*base+p.word]!
  let start' := (move p.root (p.word/tailBase)).z.toNat
  let prefix' := start'*base+(p.word%tailBase)*6
  let next := ((List.range 6).filter fun k => allowed width p.seen (move p.now k)).map
    fun k => q[prefix'+k]!
  qmin≤here && here≤10000000 && next.all (fun n => qmin≤n) && den*next.sum≤num*here

def checkFrom (width : ℕ) (ok : Prefix → Bool) : ℕ → Prefix → Bool
  | 0,p => ok p
  | n+1,p => (List.range 6).all fun k =>
      !(allowed width p.seen (move p.now k)) || checkFrom width ok n (step p k)

def start (z : ℕ) : Prefix :=
  let p : Site := ⟨0,0,z⟩
  ⟨p,p,[p],0⟩

def checkRows (packed : String) (width memory num den qmin : ℕ) : Bool :=
  let q := weights packed width memory
  (List.range width).all fun z => checkFrom width (row width memory num den qmin q) memory (start z)

theorem seven_real_rows : checkRows sevenData 7 7 45819 10000 843841=true := by native_decide
theorem six_real_rows : checkRows sixData 6 7 45283 10000 937984=true := by native_decide
theorem seven_contraction : (1091:ℕ)*45819 < 5000*10000 := by decide
theorem six_contraction : (22:ℕ)*45283 < 100*10000 := by decide

/-- Any actual legal history occurs in the checked list, independently of weights. -/
inductive Reach (width : ℕ) : ℕ → Prefix → Prefix → Prop
  | zero (p) : Reach width 0 p p
  | next {n p q} (k : ℕ) (hk : k<6) (valid : allowed width p.seen (move p.now k)=true)
      (h : Reach width n (step p k) q) : Reach width (n+1) p q

theorem checked_history {width n : ℕ} {p q : Prefix} (ok : Prefix → Bool)
    (h : Reach width n p q) (tested : checkFrom width ok n p=true) : ok q=true := by
  induction h with
  | zero => exact tested
  | next k hk valid _ ih =>
    apply ih
    have he := List.all_eq_true.mp tested k (List.mem_range.mpr hk)
    simpa [valid] using he

theorem actual_rows {data : String} {w m num den lo z : ℕ} {p : Prefix}
    (check : checkRows data w m num den lo=true) (hz : z<w) (h : Reach w m (start z) p) :
    row w m num den lo (weights data w m) p=true :=
  checked_history _ h (List.all_eq_true.mp check z (List.mem_range.mpr hz))

/-- Number of k-step continuations on any finite nonnegative transition graph. -/
def walks {V : Type*} [Fintype V] (A : V → V → ℝ) : ℕ → V → ℝ
  | 0,_ => 1
  | n+1,i => ∑ j,A i j*walks A n j

theorem weighted_walks {V : Type*} [Fintype V] (A : V → V → ℝ) (q : V → ℝ)
    (c : ℝ) (hc : 0≤c) (ha : ∀ i j, 0≤A i j) (hq : ∀ i, 1≤q i)
    (hrow : ∀ i, ∑ j,A i j*q j ≤ c*q i) (n : ℕ) (i : V) :
    walks A n i ≤ c^n*q i := by
  induction n generalizing i with
  | zero => simpa [walks] using hq i
  | succ n ih =>
    calc
      walks A (n+1) i ≤ ∑ j,A i j*(c^n*q j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (ha i j)
      _ = c^n*∑ j,A i j*q j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ c^n*(c*q i) := mul_le_mul_of_nonneg_left (hrow i) (pow_nonneg hc _)
      _ = c^(n+1)*q i := by rw [pow_succ,mul_assoc]

/-- A geometric bound for every truncated tail; in particular uniform in the
largest walk length. q may be normalized by its verified positive minimum. -/
theorem weighted_tail {V : Type*} [Fintype V] (A : V → V → ℝ) (q : V → ℝ)
    (c t : ℝ) (hc : 0≤c) (ht : 0≤t) (small : t*c<1) (ha : ∀ i j, 0≤A i j)
    (hq : ∀ i, 1≤q i) (hrow : ∀ i, ∑ j,A i j*q j ≤ c*q i) (n k : ℕ) (i : V) :
    ∑ j∈Finset.range k, t^(n+j)*walks A (n+j) i ≤ q i*(t*c)^n/(1-t*c) := by
  have geom : ∑ j∈Finset.range k,(t*c)^j ≤ 1/(1-t*c) := by
    apply (le_div_iff (sub_pos.mpr small)).mpr
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg (mul_nonneg ht hc) k]
  calc
    _ ≤ ∑ j∈Finset.range k,t^(n+j)*(c^(n+j)*q i) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (weighted_walks A q c hc ha hq hrow _ i) (pow_nonneg ht _))
    _ = (q i*(t*c)^n)*∑ j∈Finset.range k,(t*c)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [pow_add,mul_pow]
      ring
    _ ≤ _ := by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left geom
        (mul_nonneg (le_trans zero_le_one (hq i)) (pow_nonneg (mul_nonneg ht hc) n))

#print axioms seven_real_rows
#print axioms six_real_rows
#print axioms actual_rows
#print axioms weighted_walks
#print axioms weighted_tail
end SlabCert144
