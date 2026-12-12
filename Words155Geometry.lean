import Words155Maps
import Flip155Duo
open Finset Mirror150 Bridge155 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {D : X → ℝ} {V : Sq X} {n : ℕ}
local notation "L" => Line X

def turn (x : L n) : L n := fun i => x i.rev

theorem turn_turn (x : L n) : turn (turn x)=x := by
  funext i
  simp [turn]

theorem turn_sum (f : L n → ℝ) : (∑ a,f a)=∑ a,f (turn a) :=
  (Equiv.sum_comp (⟨turn,turn,turn_turn,turn_turn⟩ : L n ≃ L n) f).symm

theorem rev_prod (f : Fin n → ℝ) : (∏ i : Fin n,f i.rev)=∏ i,f i :=
  Equiv.prod_comp (⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩ : Fin n ≃ Fin n) f

theorem turn_strip (sym : ∀ i j,V i j=V j i) (x y : L (n+1)) :
    strip D V (n+1) (turn x) (turn y)=strip D V (n+1) x y := by
  have eq (a b : L (n+1)) :
      strip D V (n+1) a b = (∏ j,D (b j)*V (a j) (b j)) *
        ∏ i : Fin n,V (b i.castSucc) (b i.succ) := by
    have e (i : Fin n) : before (b 0) (Fin.tail b) i=b i.castSucc := by
      rw [←before_succ (b 0) b i]
      simpa using (before_cons (b 0) (b 0) (Fin.tail b) i).symm
    simp only [strip]
    rw [row,prod_mul_distrib,Fin.prod_univ_succ (f:=fun j => D (b j)*V (a j) (b j))]
    simp only [e,Fin.tail,mul_assoc]
  rw [eq,eq]
  congr 1
  · exact rev_prod (fun j => D (y j)*V (x j) (y j))
  · refine Eq.trans ?_ (rev_prod (fun i : Fin n => V (y i.castSucc) (y i.succ)))
    apply prod_congr rfl
    intro i _
    rw [sym]
    simp [turn,Fin.rev_succ,Fin.rev_castSucc]

theorem strip_corn_entry (b e i j : X) (x a : L n) :
    strip D V (n+2) (corn b x e) (corn i a j) =
      D i * V b i * Bridge155.strip D V i j a * D j * V e j *
      (∏ k,V (x k) (a k)) := by
  simp only [corn,strip,Fin.cons_zero,Fin.cons_zero,Fin.tail_cons,Fin.tail_cons]
  have e1 : row D V (Fin.snoc x e) i (Fin.snoc a j) =
      strand D V i (Fin.snoc a j) * (∏ k,V ((Fin.snoc x e : L (n+1)) k) ((Fin.snoc a j : L (n+1)) k)) := by
    simp only [row,strand,prod_mul_distrib]
    ring
  have e2 : strand D V i (Fin.snoc a j) = Bridge155.strip D V i j a * D j := by
    rw [strand,Fin.prod_univ_castSucc,Fin.snoc_last]
    have q (k : Fin n) : before i (Fin.snoc a j) k.castSucc=before i a k := by
      simp only [before,Fin.coe_castSucc]
      split
      · rfl
      · rw [show (⟨k.val-1,by omega⟩ : Fin (n+1))=(⟨k.val-1,by omega⟩ : Fin n).castSucc from rfl,
          Fin.snoc_castSucc]
    have l : before i (Fin.snoc a j) (Fin.last n)=lastOf i a := by
      cases n with
      | zero => rw [lastOf_zero]; exact before_zero _ _
      | succ n =>
        rw [show Fin.last (n+1)=(Fin.last n).succ from rfl,before_succ,
          Fin.snoc_castSucc,lastOf_succ]
    simp only [l,q,Fin.snoc_castSucc,Bridge155.strip,prod_mul_distrib]
    ring
  rw [e1,e2,Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last,Fin.snoc_castSucc]
  ring

theorem strip_strand (x a : L (n+1)) :
    strip D V (n+1) x a = D (a 0) * strand D V (a 0) (Fin.tail a) *
      (∏ i,V (x i) (a i)) := by
  rw [strip,Fin.prod_univ_succ (f:=fun i => V (x i) (a i))]
  simp only [row,strand,prod_mul_distrib,Fin.tail]
  ring

theorem strip_peel (x a : L (n+1)) :
    strip D V (n+1) x a = D (a 0) * V (x 0) (a 0) *
      strand D V (a 0) (Fin.tail a) * (∏ i,V (Fin.tail x i) (Fin.tail a i)) := by
  rw [strip_strand,Fin.prod_univ_succ]
  simp only [Fin.tail]
  ring

theorem tail_last (x : L (n+1)) :
    lastOf (x 0) (Fin.tail x) = x (Fin.last n) := by
  rw [←lastOf_cons (x 0),Fin.cons_self_tail,lastOf_succ]

theorem strip_duo_out (sym : ∀ i j,V i j=V j i) (x y a d : L (n+1)) :
    strip D V (2*(n+1)) (duo x y) (duo a d) =
      strip D V (n+1) x a * V (a (Fin.last n)) (d (Fin.last n)) * strip D V (n+1) y d := by
  change strip D V (2*n+2) (corn (x 0) (duo (Fin.tail x) (Fin.tail y)) (y 0))
    (corn (a 0) (duo (Fin.tail a) (Fin.tail d)) (d 0)) = _
  rw [strip_corn_entry,strip_duo D V sym,kernel_duo,strip_peel,strip_peel,tail_last,tail_last]
  ring

theorem strip_zip_out (sym : ∀ i j,V i j=V j i) (x y a d : L (n+1)) (c b : X) :
    strip D V (2*(n+1)+1) (zip x c y) (zip a b d) =
      (V b (a (Fin.last n)) * strip D V (n+1) x a) *
       (D b * V c b) * (V b (d (Fin.last n)) * strip D V (n+1) y d) := by
  change strip D V ((2*n+1)+2) (corn (x 0) (zip (Fin.tail x) c (Fin.tail y)) (y 0))
    (corn (a 0) (zip (Fin.tail a) b (Fin.tail d)) (d 0)) = _
  have z (u : L (n+1)) : Bridge155.strip D V (u 0) b (Fin.tail u) =
      strand D V (u 0) (Fin.tail u) * V b (u (Fin.last n)) := by
    rw [Bridge155.strip,tail_last,sym _ b,strand,prod_mul_distrib]
  rw [strip_corn_entry,strip_zip D V sym,kernel_zip,strip_peel,strip_peel,z,z]
  ring

theorem even_entry (sym : ∀ i j,V i j=V j i) (x y a d : L (n+1)) :
    strip D V (2*(n+1)) (duo (turn x) (turn y)) (duo (turn a) (turn d)) =
      strip D V (n+1) x a * V (a 0) (d 0) * strip D V (n+1) y d := by
  rw [strip_duo_out sym,turn_strip sym,turn_strip sym]
  simp [turn]

theorem odd_entry (sym : ∀ i j,V i j=V j i) (x y a d : L n) (c b : X) :
    strip D V (2*n+1) (zip (turn x) c (turn y)) (zip (turn a) b (turn d)) =
      touch D V n b x a * (D b * V c b) * touch D V n b y d := by
  cases n with
  | zero => simp [strip,zip,touch,row]
  | succ n =>
    rw [strip_zip_out sym,turn_strip sym,turn_strip sym,touch_entry,touch_entry]
    simp [turn]

#print axioms turn_strip
#print axioms even_entry
#print axioms odd_entry
end Words155
