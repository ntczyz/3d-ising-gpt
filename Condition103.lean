import Incident102
import Bypass102

namespace Condition103
open Sparse57 (Point)
open Incident102 (Edge tip sign)
open Finset
open BigOperators
noncomputable section

/-- A path vertex carries its index. Every exterior vertex carries none. -/
def spin {n : ℕ} (idx : Point → Option (Fin n)) (out : Point → Bool)
    (s : Fin n → Bool) (p : Point) : ℝ :=
  match idx p with
  | none => sign (out p)
  | some i => sign (s i)

def ext {n : ℕ} (idx : Point → Option (Fin n)) (out : Point → Bool) (e : Edge) : ℝ :=
  match idx e.1, idx (tip e) with
  | none,none => sign (out e.1)*sign (out (tip e))
  | _,_ => 0

def pair {n : ℕ} (idx : Point → Option (Fin n)) (s : Fin n → Bool) (e : Edge) : ℝ :=
  match idx e.1, idx (tip e) with
  | some i,some j => sign (s i)*sign (s j)
  | _,_ => 0

def source {n : ℕ} (idx : Point → Option (Fin n)) (out : Point → Bool) (e : Edge) (i : Fin n) : ℝ :=
  match idx e.1, idx (tip e) with
  | some j,none => if i=j then sign (out (tip e)) else 0
  | none,some j => if i=j then sign (out e.1) else 0
  | _,_ => 0

theorem effective_energy {n : ℕ} (E : Finset Edge) (idx : Point → Option (Fin n))
    (out : Point → Bool) (s : Fin n → Bool) :
    E.sum (fun e => spin idx out s e.1 * spin idx out s (tip e)) =
      E.sum (ext idx out)+E.sum (pair idx s)+
        ∑ i, sign (s i)*E.sum (fun e => source idx out e i) := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases hh : idx e.1 <;> cases ht : idx (tip e) <;>
    simp [spin,ext,pair,source,hh,ht,Finset.sum_ite_eq',mul_ite,mul_comm]

def lookup (r : ℕ) (p : Point) : Option (Fin (r+4)) := by
  classical
  exact if h : ∃ i : Fin (r+4), Bypass102.site r i=p then some h.choose else none

theorem lookup_iff (r : ℕ) (hr : 1≤r) (p : Point) (i : Fin (r+4)) :
    lookup r p=some i ↔ Bypass102.site r i=p := by
  classical
  unfold lookup
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro eq
      rw [←eq]
      exact h.choose_spec
    · intro hi
      have eq := h.choose_spec.trans hi.symm
      rcases lt_trichotomy h.choose.val i.val with lt|he|gt
      · exact False.elim (Bypass102.injective_on_path r _ _ (by exact_mod_cast lt) (by exact_mod_cast hr) eq)
      · exact Fin.ext he
      · exact False.elim (Bypass102.injective_on_path r _ _ (by exact_mod_cast gt) (by exact_mod_cast hr) eq.symm)
  · simp; exact fun eq => h ⟨i,eq⟩

theorem unit_edge (e : Edge) : Walk98.dist e.1 (tip e)=1 := by
  rcases e with ⟨⟨x,y,z⟩,d⟩
  fin_cases d <;> simp [tip,Walk98.dist]

theorem true_pairs (r : ℕ) (hr : 1≤r) (e : Edge) (i j : Fin (r+4))
    (hi : lookup r e.1=some i) (hj : lookup r (tip e)=some j) :
    i.val+1=j.val ∨ j.val+1=i.val := by
  have a := (lookup_iff r hr _ _).mp hi
  have b := (lookup_iff r hr _ _).mp hj
  have h := unit_edge e
  rw [←a,←b] at h
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · left
    have he := (Bypass102.induced r i j (by exact_mod_cast hr) (by positivity)
      (by exact_mod_cast lt) (by have := j.isLt; omega)).mp h
    omega
  · have hh : i=j := Fin.ext eq
    subst j
    simp [Walk98.dist_self] at h
  · right
    rw [Walk98.dist_comm] at h
    have he := (Bypass102.induced r j i (by exact_mod_cast hr) (by positivity)
      (by exact_mod_cast gt) (by have := i.isLt; omega)).mp h
    omega

end
end Condition103


