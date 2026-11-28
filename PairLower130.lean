import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PairLower130
open scoped BigOperators
noncomputable section

def cut (x y : Bool) : Nat := if x=y then 0 else 1
theorem cut_symm (x y : Bool) : cut x y=cut y x := by cases x <;> cases y <;> rfl
theorem cut_self (x : Bool) : cut x x=0 := by simp [cut]

variable {I V : Type} [DecidableEq I] [DecidableEq V]
def joint (edges : Finset I) (a b : I → V) (u v : V) := edges.filter
  (fun i => (a i=u ∧ b i=v) ∨ (a i=v ∧ b i=u))
def outer (edges : Finset I) (a b : I → V) (u v : V) := edges.filter
  (fun i => (a i=u ∧ b i≠u ∧ b i≠v) ∨ (b i=u ∧ a i≠u ∧ a i≠v))
def other (a b : I → V) (u : V) (i : I) := if a i=u then b i else a i
def energy (edges : Finset I) (a b : I → V) (s : V → Bool) :=
  ∑ i∈edges,cut (s (a i)) (s (b i))
def weight (edges : Finset I) (a b : I → V) (w : ℝ) (s : V → Bool) :=
  w^(energy edges a b s)
def corr [Fintype V] (edges : Finset I) (a b : I → V) (u v : V) (w : ℝ) :=
  (∑ s : V → Bool,(if s u=s v then (1:ℝ) else -1)*weight edges a b w s)/
  (∑ s : V → Bool,weight edges a b w s)

def fill (u v : V) (s : V → Bool) (i j : Bool) : V → Bool :=
  fun x => if x=u then i else if x=v then j else s x
def outside (edges : Finset I) (a b : I → V) (u v : V) :=
  edges.filter (fun e => a e≠u ∧ a e≠v ∧ b e≠u ∧ b e≠v)

theorem energy_split (edges : Finset I) (a b : I → V) (u v : V) (ne : u≠v)
    (s : V → Bool) (i j : Bool) :
    energy edges a b (fill u v s i j)=
      energy (outside edges a b u v) a b s + (joint edges a b u v).card*cut i j+
      (∑ e∈outer edges a b u v,cut i (s (other a b u e)))+
      (∑ e∈outer edges a b v u,cut j (s (other a b v e))) := by
  rw [show (joint edges a b u v).card*cut i j=∑ _∈joint edges a b u v,cut i j by simp]
  simp only [energy,outside,joint,outer,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases au : a e=u <;> by_cases av : a e=v <;> by_cases bu : b e=u <;> by_cases bv : b e=v
  all_goals simp_all [fill,other,cut_self,cut_symm j i,cut_symm (s (a e)) i,cut_symm (s (a e)) j]

-- Number of unsatisfied exterior bonds for the false and true assignments.
theorem both_counts (T : Finset I) (f : I → Bool) :
    (∑ e∈T,cut false (f e)) + (∑ e∈T,cut true (f e)) = T.card := by
  rw [←Finset.sum_add_distrib]
  have point (e : I) : cut false (f e)+cut true (f e)=1 := by cases f e <;> rfl
  simp [point]

def count (m : Nat) (i : Bool) := if i then 5-m else m
def cost (m n : Nat) (i j : Bool) := cut i j+count m i+count n j

theorem local_energy (edges : Finset I) (a b : I → V) (u v : V) (ne : u≠v)
    (hj : (joint edges a b u v).card=1) (hu : (outer edges a b u v).card=5)
    (hv : (outer edges a b v u).card=5) (s : V → Bool) :
    ∃ m≤5,∃ n≤5,∀ i j, energy edges a b (fill u v s i j)=
      energy (outside edges a b u v) a b s+cost m n i j := by
  have h (x y : V) (hx : (outer edges a b x y).card=5) :
      ∃ m≤5,∀ i, (∑ e∈outer edges a b x y,cut i (s (other a b x e)))=count m i := by
    have hsum := both_counts (outer edges a b x y) (fun e => s (other a b x e))
    rw [hx] at hsum
    refine ⟨∑ e∈outer edges a b x y,cut false (s (other a b x e)),by omega,?_⟩
    intro i
    cases i
    · rfl
    · change _=5-_
      omega
  obtain ⟨m,hm,hM⟩ := h u v hu
  obtain ⟨n,hn,hN⟩ := h v u hv
  refine ⟨m,hm,n,hn,fun i j => ?_⟩
  rw [energy_split edges a b u v ne,hj,one_mul,hM,hN]
  simp [cost,Nat.add_assoc]

def cap (w : ℝ) := 1+2*w^6+w^10

-- At every exterior configuration, parallel-center mass is at most 1+w^10,
-- and antiparallel-center mass is at least 2*w^6 (local common factor stripped).
theorem local_bound (w : ℝ) (hw : 0≤w) (h1 : w≤1) (m n : Nat) (hm : m≤5) (hn : n≤5) :
    4*w^6 * (∑ p : Bool×Bool,w^cost m n p.1 p.2) ≤
    cap w * (∑ p : Bool×Bool,(if p.1=p.2 then (0:ℝ) else 2)*w^cost m n p.1 p.2) := by
  let i := m+n
  let j := (5-m)+(5-n)
  let k := 1+m+(5-n)
  let t := 1+(5-m)+n
  have ij : i+j=10 := by dsimp [i,j]; omega
  have kt : k+t=12 := by dsimp [k,t]; omega
  have A := mul_nonneg (sub_nonneg.mpr (pow_le_one i hw h1)) (sub_nonneg.mpr (pow_le_one j hw h1))
  have ip : w^i*w^j=w^10 := by rw [←pow_add,ij]
  have S : w^i+w^j≤1+w^10 := by nlinarith only [A,ip]
  have dp : w^k*w^t=(w^6)^2 := by rw [←pow_add,kt]; ring
  have D : 2*w^6≤w^k+w^t := by
    by_contra! h
    have sq := mul_self_lt_mul_self (by positivity : 0≤w^k+w^t) h
    nlinarith only [sq,sq_nonneg (w^k-w^t),dp]
  have bd' := mul_le_mul_of_nonneg_left S (by positivity : 0≤2*w^6)
  have bd'' := mul_le_mul_of_nonneg_right D (by positivity : 0≤1+w^10)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,cost,cut,count,ite_true,ite_false,
    Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,zero_add,zero_mul]
  change 4*w^6*(w^j+w^t+(w^k+w^i)) ≤ cap w*(2*w^t+(2*w^k+0))
  unfold cap
  nlinarith only [bd',bd'']

-- If all ten exterior spins coincide the four-state conditional bound is attained.
theorem homogeneous (w : ℝ) (m : Nat) (h : m=0 ∨ m=5) :
    (∑ p : Bool×Bool,(if p.1=p.2 then (0:ℝ) else 2)*w^cost m m p.1 p.2)/
     (∑ p : Bool×Bool,w^cost m m p.1 p.2)=4*w^6/cap w := by
  rcases h with rfl|rfl <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,cost,cut,count,cap] <;>
    congr 1 <;> ring

def Exterior (u v : V) := {x : V // x≠u ∧ x≠v} → Bool
private noncomputable instance extFinite [Fintype V] (u v : V) : Fintype (Exterior u v) := by
  classical
  unfold Exterior
  infer_instance

def bg (u v : V) (f : Exterior u v) (x : V) := if h : x≠u ∧ x≠v then f ⟨x,h⟩ else false
def spins (u v : V) (p : Exterior u v × (Bool×Bool)) := fill u v (bg u v p.1) p.2.1 p.2.2

def split (u v : V) (ne : u≠v) : (Exterior u v × (Bool×Bool)) ≃ (V → Bool) where
  toFun := spins u v
  invFun s := (fun x => s x.val,s u,s v)
  left_inv := by
    rintro ⟨f,i,j⟩
    apply Prod.ext
    · funext x
      simp [spins,fill,bg,x.property.1,x.property.2]
    · simp [spins,fill,ne.symm]
  right_inv := by
    intro s
    funext x
    by_cases hu : x=u <;> by_cases hv : x=v <;> simp_all [spins,fill,bg]

theorem graph_bound [Fintype V] (edges : Finset I) (a b : I → V) (u v : V) (ne : u≠v)
    (w : ℝ) (hw : 0<w) (h1 : w≤1) (hj : (joint edges a b u v).card=1)
    (hu : (outer edges a b u v).card=5) (hv : (outer edges a b v u).card=5) :
    4*w^6/(1+2*w^6+w^10)≤1-corr edges a b u v w := by
  classical
  let W := weight edges a b w
  let d := fun s : V → Bool => (if s u=s v then (0:ℝ) else 2)*W s
  let Z := ∑ s,W s
  have zpos : 0<Z := Finset.sum_pos (fun s _ => pow_pos hw _) Finset.univ_nonempty
  have fibre (f : Exterior u v) : 4*w^6*(∑ p : Bool×Bool,W (spins u v (f,p)))≤
      cap w*(∑ p : Bool×Bool,d (spins u v (f,p))) := by
    let s := bg u v f
    let e := energy (outside edges a b u v) a b s
    obtain ⟨m,hm,n,hn,costs⟩ := local_energy edges a b u v ne hj hu hv s
    have wt (p : Bool×Bool) : W (spins u v (f,p))=w^e*w^(cost m n p.1 p.2) := by
      change w^(energy edges a b (fill u v s p.1 p.2))=_
      rw [costs,pow_add]
    have delta (p : Bool×Bool) : d (spins u v (f,p)) =
        w^e *((if p.1=p.2 then (0:ℝ) else 2)*w^(cost m n p.1 p.2)) := by
      dsimp only [d]
      rw [wt]
      simp only [spins,fill,ite_true,ne.symm,if_false]
      ring
    simp only [wt,delta,←Finset.mul_sum]
    calc
      _ = w^e*(4*w^6*(∑ p : Bool×Bool,w^cost m n p.1 p.2)) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left (local_bound w hw.le h1 m n hm hn) (pow_nonneg hw.le e) using 1
        ring
  have distribute (g : (V → Bool) → ℝ) :
      (∑ s,g s)=∑ f : Exterior u v,∑ p : Bool×Bool,g (spins u v (f,p)) := by
    calc
      _ = ∑ p : Exterior u v × (Bool×Bool),g (spins u v p) :=
        (Fintype.sum_equiv (split u v ne) _ _ (fun _ => rfl)).symm
      _ = _ := Fintype.sum_prod_type
  have aggregate : 4*w^6*Z ≤ cap w*(∑ s,d s) := by
    dsimp only [Z]
    rw [distribute W,distribute d,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun f _ => fibre f)
  have id : (∑ s,d s)=Z-∑ s,(if s u=s v then (1:ℝ) else -1)*W s := by
    dsimp only [Z]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s u=s v <;> simp [d,h]
    ring
  have capPos : 0<cap w := by unfold cap; positivity
  change 4*w^6/cap w≤1-(∑ s,(if s u=s v then (1:ℝ) else -1)*W s)/Z
  rw [show 1-(∑ s,(if s u=s v then (1:ℝ) else -1)*W s)/Z=
    (Z-(∑ s,(if s u=s v then (1:ℝ) else -1)*W s))/Z by field_simp [zpos.ne']]
  apply (div_le_div_iff capPos zpos).mpr
  rw [←id,mul_comm _ (cap w)]
  exact aggregate

end
end PairLower130
