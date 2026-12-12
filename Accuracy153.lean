import Kernel153
open Finset Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150 Fold151Rank Words151
open Bridge153 (order)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Disjoint153
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {s x y t q α : ℝ} {G : Finset (J × J)}
variable {h : Config J → ℝ} {w : List J} {n m : ℕ}

def center (P f : Config J → Config J → ℝ) (i j : Config J) :=
  (1/2:ℝ)*(f i j-row P f i)

theorem center_bound {P f : Config J → Config J → ℝ} {π : Config J → ℝ} {r : ℝ}
    (k : Mixing P π r) (hf : ∀ i j,|f i j|≤1) (i j : Config J) : |center P f i j|≤1 := by
  unfold center
  have h := abs_le.mp (k.row_bound hf i)
  have g := abs_le.mp (hf i j)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem centered (eig : PositivePair t q G α h) (f : Config J → Config J → ℝ)
    (i : Config J) :
    ∑ j, T t q G i j*h j*center (transition (T t q G) α h) f i j = 0 := by
  let v := fun j => T t q G i j*h j
  have e : ∑ j,v j=α*h i := eig.eigen i
  have a : row (transition (T t q G) α h) f i = (∑ j, v j*f i j)/(α*h i) := by
    simp only [row,transition,v,div_mul_eq_mul_div,←sum_div]
  have b := mul_pos eig.root (eig.positive i)
  have c := mul_div_cancel₀ (∑ j,v j*f i j) b.ne'
  simp only [center,a,mul_left_comm _ (1/2:ℝ),←mul_sum,mul_sub,sum_sub_distrib,←sum_mul]
  rw [←mul_sub]
  change (1/2:ℝ)*((∑ j,v j*f i j) - (∑ j,v j)*((∑ j,v j*f i j)/(α*h i)))=0
  rw [e,c,sub_self,mul_zero]

def report (t q : ℝ) (G : Finset (J × J)) (w : List J) (n m : ℕ) (y : ℝ) :=
  physical (T t q (Bridge153.union (dots m) G)) y (n+2) (order (List.finRange m) w) 0

theorem law_report (ht : 0<t) (lt : t<1) (hq : 1≤q) (p : Pair t q G w n m x y) :
    FlowLaw (report t q G w n m y) :=
  physical_flow (fun i j => (entry_pos t q ht lt hq _ i j).le) p.2 0

def error (U s : ℝ) := 2*(U+2*s^2)/s

theorem residual_bound (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    (p : Pair t q G w n m x y) (eig : PositivePair t q G α h) (sp : 0<s) (sm : s≤1/2) :
    Accurate (report t q G w n m y) (transition (T t q G) α h) (error (allowance q D n m) s) := by
  intro f hf
  have a := law_report ht lt hq p
  have k := genuine ht lt hq hc eig
  let A := report t q G w n m y
  let P := transition (T t q G) α h
  have h0 := (rate ht lt hq hc D hg nw hw p eig).2
  have b (v : ℝ) (hv : |v|≤1/2) : v*A (center P f) ≤ allowance q D n m+2*v^2 := by
    have g := physical_mean ht lt hq List.mem_finRange hw p.1 p.2 eig
      (center P f) (center_bound k hf) (centered eig f) 0 hv
    exact g.trans (add_le_add_right h0 _)
  have b1 := b s ((abs_of_pos sp).le.trans sm)
  have b2 := b (-s) (by rwa [abs_neg,abs_of_pos sp])
  have d : A (center P f) = (1/2:ℝ)*(A f-leftLaw A (row P f)) := by
    rw [show center P f=(fun i j => (1/2:ℝ)*(f i j-row P f i)) from rfl]
    exact (a.scale _ (fun i j => f i j-row P f i)).trans
      (congrArg (fun x => (1/2:ℝ)*x) (a.minus f (fun i _ => row P f i)))
  rw [d] at b1 b2
  change |A f-leftLaw A (row P f)| ≤ _
  rw [error,le_div_iff sp,←abs_of_pos sp,←abs_mul,abs_of_pos sp]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms centered
#print axioms law_report
#print axioms residual_bound
end Disjoint153
