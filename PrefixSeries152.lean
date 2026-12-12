import Strict152
import Words152
open Finset Mirror150 Tile148 Return150 Restart151 Real Fold151Rank
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace PrefixRoot152
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q x y : ℝ} {E : Finset (I × I)} {n : ℕ}

def debt (c : ℝ) (n j : ℕ) := price c (n+2)/((n+1:ℝ)*(n+2:ℝ)^j)

theorem debt_diff (c : ℝ) (n j : ℕ) : debt c n j-debt c n (j+1) =
    price c (n+2) / ((↑(n+1):ℝ)+1)^(j+1) := by
  have h : ((↑(n+1):ℝ)+1) = (n+2:ℝ) := by push_cast; ring
  rw [h,debt,debt,pow_succ]
  field_simp
  ring

theorem chain_price (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup)
    (early : Root (n+2) u (T t q E) x) (late : Root (n+2) (u++w) (T t q E) y) :
    debt (q^(D+2)) n u.length-debt (q^(D+2)) n (u++w).length ≤ log y-log x := by
  induction w generalizing u x with
  | nil =>
    rw [List.append_nil] at late ⊢
    rw [unique ht lt hq early late,sub_self,sub_self]
  | cons i w ih =>
    have e : u++(i::w)=(u++[i])++w := by simp
    have f : i∉u := fun a => List.disjoint_left.mp (List.nodup_append.mp nd).2.2 a
      (List.mem_cons_self ..)
    rw [e] at nd late ⊢
    obtain ⟨z,root⟩ := exists_root ht lt hq E (u++[i]) (n+1)
    have a := (strict_price ht lt hq hc D hd u i f early root).2
    rw [←debt_diff] at a
    have b := ih _ nd root late
    rw [List.length_append,List.length_singleton] at b
    linarith

theorem both_bounds (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i,i∈u++w)
    (early : Root (n+2) u (T t q E) x) (late : Root (n+2) (u++w) (T t q E) y) :
    let c := q^(D+2)
    let a := factor q D
    let L := loss c (n+1)
    debt c n u.length-debt c n (u++w).length ≤ log y-log x ∧
    log y-log x ≤ Words152.error a L u.length := by
  refine ⟨chain_price ht lt hq hc D hd u w nd early late,?_⟩
  obtain ⟨xp,h,nn,hp,eig⟩ := early
  have b := (Words152.ratio_bound ht lt hq hc D hd u w nd all n
    (terminal all late) xp nn hp eig).2
  have k := log_le_log (div_pos late.1 xp) b
  rw [log_div late.1.ne' xp.ne',log_exp] at k
  exact k

#print axioms debt_diff
#print axioms chain_price
#print axioms both_bounds
end PrefixRoot152
