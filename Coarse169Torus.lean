import Coarse169Split
import Mathlib.Algebra.Ring.Fin
open Gate165 Grid165 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Coarse169

def turnBy (n : ℕ) := Equiv.addRight (1:Fin (n+1))

theorem around {n : ℕ} (f : Fin (n+1) → Bool)
    (h : ∀ i,f (turnBy n i)=f i) (j : Fin (n+1)) : f j=f 0 := by
  have e (k : ℕ) : f (k : Fin (n+1))=f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (h _).trans ih
  have v : (j.val : Fin (n+1))=j := by
    apply Fin.ext
    change j.val % (n+1) = j.val
    exact Nat.mod_eq_of_lt j.isLt
  exact v ▸ e j.val

abbrev Cells (m n p : ℕ) := Cell (Fin (m+1)) (Fin (n+1)) (Fin (p+1))
def torus (m n p : ℕ) : Motion (Fin (m+1)) (Fin (n+1)) (Fin (p+1)) :=
  ⟨turnBy m,turnBy n,turnBy p⟩

variable {m n p : ℕ}

theorem on_cells (f : State (Cells m n p))
    (h : ∀ i a,f (step (torus m n p) i a)=f a)
    (a : Cells m n p) : f a=f (0,0,0) := by
  rcases a with ⟨i,j,k⟩
  calc
    _ = f (0,j,k) := around (fun t => f (t,j,k)) (fun t => h .x (t,j,k)) i
    _ = f (0,0,k) := around (fun t => f (0,t,k)) (fun t => h .y (0,t,k)) j
    _ = f (0,0,0) := around (fun t => f (0,0,t)) (fun t => h .z (0,0,t)) k

def twin (m n p : ℕ) (c : Bool) : Gauge (Cells m n p) := (fun _ => c,fun _ => c)

theorem only_two {h : Gauge (Cells m n p)} (q : h ∈ neutral A (B (torus m n p))) :
    h=twin m n p (h.1 (0,0,0)) := by
  have e := (mem_filter.mp q).2
  have w : h.1=h.2 := funext (fun a => e (a,false,false,false))
  have s (i : Axis) (a : Cells m n p) : h.1 (step (torus m n p) i a)=h.1 a := by
    refine (congrFun w _).trans ?_
    cases i
    · exact (e (a,true,false,false)).symm
    · exact (e (a,false,true,false)).symm
    · exact (e (a,false,false,true)).symm
  have j := funext (on_cells h.1 s)
  exact Prod.ext j (w.symm.trans j)

theorem size_two (m n p : ℕ) :
    (neutral A (B (torus m n p))).card=2 := by
  have e : neutral A (B (torus m n p)) = univ.image (twin m n p) := by
    ext h
    constructor
    · intro q
      exact mem_image.mpr ⟨_,mem_univ _,(only_two q).symm⟩
    · intro t
      obtain ⟨c,_,rfl⟩ := mem_image.mp t
      exact mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩
  have inj : Function.Injective (twin m n p) :=
    fun _ _ eq => congrFun (congrArg Prod.fst eq) (0,0,0)
  rw [e,card_image_of_injective _ inj,card_univ,Fintype.card_bool]

theorem half_torus (m n p : ℕ) (K : ℝ) :
    Z (torus m n p) K = pairsum (torus m n p) (fun _ _ => K) / 2 := by
  have t := homogeneous (torus m n p) K
  rw [size_two,Nat.cast_ofNat] at t
  rw [eq_div_iff (by norm_num : (2:ℝ)≠0),mul_comm]
  exact t

#print axioms only_two
#print axioms size_two
#print axioms half_torus
end Coarse169
