import Isolated227
set_option autoImplicit false
namespace Six227
open Ferro198 GraphSources105 Finset Real
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I]

theorem dec (E : Finset I) (e : I) (a b : I→V) (i : V) (h : e∈E) :
    deg a b (E.erase e) i + ends (a e) (b e) i=deg a b E i :=
  sum_erase_add _ _ h

theorem readEdge (a b : I→V) (e : I) (i : V) (p : i=a e ∨ i=b e) :
    ∃j,ends (a e) (b e)=ends i j := by
  rcases p with rfl|rfl
  · exact ⟨_,rfl⟩
  · refine ⟨a e,?_⟩
    funext v
    exact add_comm _ _

theorem bondStep (E : Finset I) (e : I) (a b : I→V) (K h : ℝ) (i j : V)
    (k : 0≤K) (p : 0≤h) (u : e∈E) (d : ends (a e) (b e)=ends i j) :
    mean (law a b (E.erase e) K h) (site i) ≤ mean (law a b E K h) (site i) ∧
    mean (law a b E K h) (site i) ≤ mean (law a b (E.erase e) K h) (site i)+
      tanh K*mean (law a b (E.erase e) K h) (site j) := by
  have g : law a b E K h=bond (law a b (E.erase e) K h) (tanh K) (ends i j) := by
    simpa only [insert_erase u,d,law] using
      step (base univ site h) (E.erase e) (fun x=>ends (a x) (b x)) (tanh K) e
        (not_mem_erase _ _)
  rw [g]
  exact oneEdge _ _ _ _ (good _ _ _ _ _ _ k p) (tanh_bounds k).1 (tanh_bounds k).2

theorem ratioDecrease (A B M t h : ℝ) (r s u : ℕ) (g : r+1≤s) (k : u≤5)
    (p : 0≤t) (q : t<1/5) (v : 0≤h)
    (x : (1-5*t)*A≤(1-5*t+r*t)*h) (y : (1-5*t)*B≤(1-5*t+u*t)*h)
    (z : M≤A+t*B) : (1-5*t)*M≤(1-5*t+s*t)*h := by
  have a : (r:ℝ)+1≤s := by exact_mod_cast g
  have c : (u:ℝ)≤5 := by exact_mod_cast k
  have b : (1-5*t)*B≤h := by
    linarith only [y,mul_le_mul_of_nonneg_right c (mul_nonneg p v)]
  have l := mul_le_mul_of_nonneg_left z (show 0≤1-5*t by linarith only [q])
  linarith only [l,x,mul_le_mul_of_nonneg_left b p,mul_le_mul_of_nonneg_right a (mul_nonneg p v)]

theorem subDegree (a b : I→V) (E : Finset I) (K h : ℝ)
    (p : 0≤K) (q : 0≤h) (v : tanh K<1/5) (d : ∀j,deg a b E j≤6) (i : V) :
    tanh h≤mean (law a b E K h) (site i) ∧
    (1-5*tanh K)*mean (law a b E K h) (site i)≤
      (1-5*tanh K+deg a b E i*tanh K)*tanh h := by
  induction E using Finset.strongInductionOn generalizing i with
  | _ E ih =>
    by_cases t : ∃e∈E,i=a e ∨ i=b e
    · obtain ⟨e,w,l⟩ := t
      obtain ⟨j,o⟩ := readEdge a b e i l
      have y : ∀j,deg a b (E.erase e) j≤6 := fun k=>by
        have a' := dec E e a b k w
        have b' := d k
        omega
      have x := ih _ (erase_ssubset w) y i
      have z := ih _ (erase_ssubset w) y j
      have m := bondStep E e a b K h i j p q w o
      have r : deg a b (E.erase e) i+1≤deg a b E i := by
        have f := dec E e a b i w
        rw [o,ends,if_pos rfl] at f
        omega
      have s : deg a b (E.erase e) j≤5 := by
        have f := dec E e a b j w
        rw [o,ends,if_pos rfl] at f
        have g := d j
        omega
      exact ⟨x.1.trans m.1,ratioDecrease _ _ _ _ _ _ _ _ r s
        (tanh_bounds p).1 v (tanh_bounds q).1 x.2 z.2 m.2⟩
    · push_neg at t
      rw [isolate a b E K h p q i t]
      have g := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (deg a b E i))
        (tanh_bounds p).1) (tanh_bounds q).1
      exact ⟨le_rfl,by linarith only [g]⟩

#print axioms bondStep
#print axioms subDegree
end
end Six227
