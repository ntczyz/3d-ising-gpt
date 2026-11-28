import Condition103

namespace Degree103
open Sparse57 (Point)
open Incident102 (Edge tip sign)
open Condition103 (source lookup)
open Finset
open BigOperators

def star (p : Point) : Finset Edge :=
  let (x,y,z) := p
  {((x,y,z),0),((x,y,z),1),((x,y,z),2),((x-1,y,z),0),((x,y-1,z),1),((x,y,z-1),2)}

theorem star_spec (p : Point) (e : Edge) :
    e∈star p ↔ e.1=p ∨ tip e=p := by
  rcases p with ⟨a,b,c⟩
  rcases e with ⟨⟨x,y,z⟩,d⟩
  fin_cases d <;> simp [star,tip] <;> omega

theorem star_card (p : Point) : (star p).card=6 := by
  rcases p with ⟨a,b,c⟩
  unfold star
  repeat' rw [Finset.card_insert_of_not_mem (by simp <;> omega)]
  rfl

theorem magnitude (r : ℕ) (hr : 1≤r) (E : Finset Edge)
    (out : Point → Bool) (i : Fin (r+4)) :
    |E.sum (fun e => source (lookup r) out e i)| ≤ 6 := by
  classical
  let S := star (Bypass102.site r i)
  have each (e : Edge) : |source (lookup r) out e i| ≤ (if e∈S then 1 else 0) := by
    cases a : lookup r e.1 with
    | none =>
      cases b : lookup r (tip e) with
      | none => simp [source,a,b]; split_ifs <;> norm_num
      | some j =>
        by_cases h : i=j
        · subst j
          have hm : e∈S := (star_spec _ _).2 (Or.inr ((Condition103.lookup_iff _ hr _ _).1 b).symm)
          simp [source,a,b,hm,sign]; split_ifs <;> norm_num
        · simp [source,a,b,h]; split_ifs <;> norm_num
    | some j =>
      cases b : lookup r (tip e) with
      | some k => simp [source,a,b]; split_ifs <;> norm_num
      | none =>
        by_cases h : i=j
        · subst j
          have hm : e∈S := (star_spec _ _).2 (Or.inl ((Condition103.lookup_iff _ hr _ _).1 a).symm)
          simp [source,a,b,hm,sign]; split_ifs <;> norm_num
        · simp [source,a,b,h]; split_ifs <;> norm_num
  calc
    _ ≤ E.sum (fun e => |source (lookup r) out e i|) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ E.sum (fun e => if e∈S then (1:ℝ) else 0) := Finset.sum_le_sum (fun e _ => each e)
    _ ≤ 6 := by
      simp only [←Finset.sum_filter,Finset.sum_const,nsmul_one]
      have h := Finset.card_le_card (show E.filter (·∈S) ⊆ S from fun _ he => (Finset.mem_filter.mp he).2)
      dsimp [S] at h
      rw [star_card] at h
      exact_mod_cast h

def connects (e : Edge) (a b : Point) :=
  (e.1=a ∧ tip e=b) ∨ (e.1=b ∧ tip e=a)

theorem unique_bond (e f : Edge) (a b : Point) (he : connects e a b)
    (hf : connects f a b) : e=f := by
  rcases e with ⟨⟨x,y,z⟩,d⟩
  rcases f with ⟨⟨u,v,w⟩,k⟩
  rcases a with ⟨aa,bb,cc⟩
  rcases b with ⟨l,m,n⟩
  fin_cases d <;> fin_cases k <;> simp [connects,tip] at he hf ⊢ <;> omega

def pathBond (r i : ℤ) : Edge :=
  if i=0 then ((0,0,0),1) else if i=r+2 then ((r+1,0,0),1)
  else ((i-1,1,0),0)

theorem pathBond_spec (r i : ℤ) (hr : 1≤r) (hi : 0≤i) (hi' : i≤r+2) :
    connects (pathBond r i) (Bypass102.site r i) (Bypass102.site r (i+1)) := by
  unfold connects pathBond Bypass102.site
  split_ifs <;> simp [tip] <;> omega

theorem full_pair (r i : ℤ) (hr : 1≤r) (hi : 0≤i) (hi' : i≤r+2) (E : Finset Edge)
    (contains : pathBond r i∈E) :
    ∃! e, e∈E ∧ connects e (Bypass102.site r i) (Bypass102.site r (i+1)) := by
  exact ⟨pathBond r i,⟨contains,pathBond_spec r i hr hi hi'⟩,
    fun e h => unique_bond e _ _ _ h.2 (pathBond_spec r i hr hi hi')⟩

def boxPoint (N : ℤ) (p : Point) :=
  -N≤p.1 ∧ p.1≤N ∧ -N≤p.2.1 ∧ p.2.1≤N ∧ -N≤p.2.2 ∧ p.2.2≤N

theorem box_contains (r i N : ℤ) (hr : 1≤r) (hN : r+1≤N)
    (hi : 0≤i) (hi' : i≤r+2) :
    boxPoint N (pathBond r i).1 ∧ boxPoint N (tip (pathBond r i)) := by
  unfold pathBond
  split_ifs <;> simp [boxPoint,tip] <;> omega

theorem full_box_pair (r i N : ℤ) (hr : 1≤r) (hN : r+1≤N)
    (hi : 0≤i) (hi' : i≤r+2) :
    ∃! e, (boxPoint N e.1 ∧ boxPoint N (tip e)) ∧
      connects e (Bypass102.site r i) (Bypass102.site r (i+1)) := by
  exact ⟨pathBond r i,⟨box_contains r i N hr hN hi hi',pathBond_spec r i hr hi hi'⟩,
    fun e h => unique_bond e _ _ _ h.2 (pathBond_spec r i hr hi hi')⟩

end Degree103



