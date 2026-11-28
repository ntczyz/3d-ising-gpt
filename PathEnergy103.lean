import Degree103
import PathSum102

namespace PathEnergy103
open Incident102 (Edge tip sign)
open Condition103 (lookup pair)
open Degree103 (pathBond)
open Finset
open BigOperators

def edge (r : ℕ) (i : Fin (r+3)) := pathBond r i

theorem edge_inj (r : ℕ) (hr : 1≤r) : Function.Injective (edge r) := by
  intro i j h
  apply Fin.ext
  unfold edge pathBond at h
  split_ifs at h <;> simp at h <;> omega

theorem endpoints (r : ℕ) (hr : 1≤r) (i : Fin (r+3)) :
    Degree103.connects (edge r i) (Bypass102.site r i.castSucc)
      (Bypass102.site r i.succ) := by
  apply Degree103.pathBond_spec <;> have := i.isLt <;> omega

theorem cell (r : ℕ) (hr : 1≤r) (i : Fin (r+3)) (s : Fin (r+4) → Bool) :
    pair (lookup r) s (edge r i)=sign (s i.castSucc)*sign (s i.succ) := by
  have toId (j : Fin (r+4)) : lookup r (Bypass102.site r j)=some j :=
    (Condition103.lookup_iff r hr _ _).2 rfl
  rcases endpoints r hr i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp only [pair,ha,hb,toId i.castSucc,toId i.succ,mul_comm]

private theorem ascending (r : ℕ) (hr : 1≤r) (e : Edge) (i j : Fin (r+4))
    (h : i.val+1=j.val)
    (conn : Degree103.connects e (Bypass102.site r i) (Bypass102.site r j)) :
    ∃ v : Fin (r+3), edge r v=e := by
  let v : Fin (r+3) := ⟨i.val,by have := j.isLt; omega⟩
  have ha : v.castSucc=i := Fin.ext rfl
  have hb : v.succ=j := Fin.ext h
  have hk := endpoints r hr v
  rw [ha,hb] at hk
  exact ⟨v, Degree103.unique_bond _ _ _ _ hk conn⟩

theorem internal_sum (r : ℕ) (hr : 1≤r) (E : Finset Edge)
    (mem : ∀ i, edge r i∈E) (s : Fin (r+4) → Bool) :
    E.sum (pair (lookup r) s)=∑ i : Fin (r+3), sign (s i.castSucc)*sign (s i.succ) := by
  classical
  let A := Finset.univ.image (edge r)
  have sub : A ⊆ E := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact mem i
  have off (e : Edge) (he : e∉A) : pair (lookup r) s e=0 := by
    cases a : lookup r e.1 with
    | none => simp [pair,a]
    | some i =>
      cases b : lookup r (tip e) with
      | none => simp [pair,a,b]
      | some j =>
        have ha := ((Condition103.lookup_iff _ hr _ _).1 a).symm
        have hb := ((Condition103.lookup_iff _ hr _ _).1 b).symm
        have em (q : ∃ v : Fin (r+3), edge r v=e) : False := by
          obtain ⟨v,hv⟩ := q
          exact he (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,hv⟩)
        rcases Condition103.true_pairs r hr e i j a b with h|h
        · exact (em (ascending r hr e i j h (Or.inl ⟨ha,hb⟩))).elim
        · exact (em (ascending r hr e j i h (Or.inr ⟨ha,hb⟩))).elim
  rw [←Finset.sum_subset sub (fun e _ he => off e he)]
  dsimp only [A]
  rw [Finset.sum_image (fun a _ b _ eq => edge_inj r hr eq)]
  exact Finset.sum_congr rfl (fun i _ => cell r hr i s)

open FourFunctions102 (Cube)

def draw : (n : ℕ) → Cube n → Bool → Fin (n+1) → Bool
  | 0,_,y,_ => y
  | n+1,s,y,i => Fin.lastCases y (draw n s.2 s.1) i

def exponent (K : ℝ) (n : ℕ) (h : PathSum102.fields n) (u : Fin (n+1) → Bool) :=
  K*(∑ i : Fin n, sign (u i.castSucc)*sign (u i.succ)) -
    ∑ i, h i*sign (u i)

theorem exponent_step (K : ℝ) (n : ℕ) (h : PathSum102.fields (n+1))
    (u : Fin (n+2) → Bool) :
    exponent K (n+1) h u = exponent K n (fun j => h j.castSucc) (fun j => u j.castSucc) +
      K*sign (u (Fin.last n).castSucc)*sign (u (Fin.last (n+1))) -
      h (Fin.last (n+1))*sign (u (Fin.last (n+1))) := by
  unfold exponent
  conv_lhs => rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (fun i => h i*sign (u i))]
  have cast (i : Fin n) : i.castSucc.succ=i.succ.castSucc := rfl
  have last : (Fin.last n).succ=Fin.last (n+1) := rfl
  simp only [cast,last]
  ring

theorem last_draw (n : ℕ) (s : Cube n) (y : Bool) : draw n s y (Fin.last n)=y := by
  cases n <;> simp [draw]

theorem path_weight (K : ℝ) (n : ℕ) (h : PathSum102.fields n)
    (x y : Bool) (s : Cube n) :
    PathSum102.weight K n h x y s =
      if draw n s y 0=x then Real.exp (exponent K n h (draw n s y)) else 0 := by
  induction n generalizing x y with
  | zero =>
    cases x <;> cases y <;> simp [draw,PathSum102.weight,exponent,PathSum102.field,sign]
  | succ n ih =>
    rw [PathSum102.weight,ih,exponent_step]
    simp only [draw,Fin.lastCases_castSucc,Fin.lastCases_last]
    change (if draw n s.2 s.1 0=x then _ else 0)* _ * _ =
      if draw n s.2 s.1 0=x then _ else 0
    rw [last_draw]
    split_ifs
    · cases s.1 <;> cases y <;> simp [PathSum102.bond,PathSum102.field,sign,
        ←Real.exp_add,sub_eq_add_neg,add_assoc]
    · simp

noncomputable def inducedField (r : ℕ) (E : Finset Edge) (out : Sparse57.Point → Bool)
    (K : ℝ) (i : Fin (r+4)) := -K*E.sum (fun e => Condition103.source (lookup r) out e i)

theorem cubic_weight (r : ℕ) (hr : 1≤r) (E : Finset Edge) (mem : ∀ i, edge r i∈E)
    (out : Sparse57.Point → Bool) (K : ℝ) (x y : Bool) (s : Cube (r+3)) :
    let σ := draw (r+3) s y
    let val := Condition103.spin (lookup r) out σ
    (if σ 0=x then Real.exp (K*E.sum (fun e => val e.1*val (tip e))) else 0) =
      Real.exp (K*E.sum (Condition103.ext (lookup r) out)) *
        PathSum102.weight K (r+3) (inducedField r E out K) x y s := by
  dsimp only
  rw [path_weight]
  split_ifs
  · rw [←Real.exp_add,Condition103.effective_energy,internal_sum r hr E mem]
    congr 1
    simp only [exponent,inducedField,neg_mul,Finset.sum_neg_distrib,
      sub_neg_eq_add,←add_assoc,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    ring
  · simp

noncomputable def cubicCell (r : ℕ) (E : Finset Edge) (out : Sparse57.Point → Bool)
    (K : ℝ) (x y : Bool) :=
  FourFunctions102.total (r+3) (fun s =>
    let σ := draw (r+3) s y
    let val := Condition103.spin (lookup r) out σ
    if σ 0=x then Real.exp (K*E.sum (fun e => val e.1*val (tip e))) else 0)

theorem cubic_cell (r : ℕ) (hr : 1≤r) (E : Finset Edge) (mem : ∀ i, edge r i∈E)
    (out : Sparse57.Point → Bool) (K : ℝ) (x y : Bool) :
    cubicCell r E out K x y =
      Real.exp (K*E.sum (Condition103.ext (lookup r) out)) *
        PathSum102.partition K (r+3) (inducedField r E out K) x y := by
  unfold cubicCell
  simp_rw [cubic_weight r hr E mem out K x y]
  simpa [PathSum102.partition,mul_comm] using
    PathSum102.linear (r+3) (PathSum102.weight K (r+3) (inducedField r E out K) x y)
      (fun _ => 0) (Real.exp (K*E.sum (Condition103.ext (lookup r) out))) 0

theorem cubic_det (r : ℕ) (hr : 1≤r) (E : Finset Edge) (mem : ∀ i, edge r i∈E)
    (out : Sparse57.Point → Bool) (K : ℝ) :
    let W := cubicCell r E out K
    W false false * W true true - W false true * W true false =
      Real.exp (K*E.sum (Condition103.ext (lookup r) out))^2 *
        (Real.exp K^2-Real.exp (-K)^2)^(r+3) := by
  dsimp only
  simp only [cubic_cell r hr E mem]
  rw [←PathSum102.det_path K (r+3) (inducedField r E out K)]
  unfold LineMemory101.det PathSum102.table
  ring

end PathEnergy103



