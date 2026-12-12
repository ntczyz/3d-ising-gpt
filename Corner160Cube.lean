import Corner160Pair
open Finset Tile148 Bridge155 Classical
open scoped BigOperators
noncomputable section
namespace Fold160
abbrev Node (n : ℕ) := Fin n → Bool
abbrev Key (n : ℕ) := Node n × Option (Fin n)
abbrev ArrayC (n : ℕ) := Key n → C
variable {n : ℕ}

def toggle (i : Fin n) (x : Node n) := fun j => if j=i then !(x j) else x j

def read (e : Key n) (x : Config (Node n)) :=
  match e.2 with
  | none => spin (x e.1)
  | some i => spin (x e.1)*spin (x (toggle i e.1))

theorem read_lin (e : Key n) (x a : Config (Node n)) :
    read e (Tile148.flip x a)=read e x * read e a := by
  obtain ⟨v,_|i⟩ := e <;> simp only [read,Corner160.mix_spin]
  ring

theorem read_sq (e : Key n) (x : Config (Node n)) : read e x^2=1 := by
  obtain ⟨v,_|i⟩ := e <;> simp [read,mul_pow,Pauli149.spin_sq]

def lower (p : ArrayC (n+1)) (b : Bool) : ArrayC n :=
  fun e => p (Fin.cons b e.1, e.2.map Fin.succ)

def seam (p : ArrayC (n+1)) (b : Bool) (v : Node n) := p (Fin.cons b v,some 0)

def row (x : Config (Node (n+1))) (b : Bool) : Config (Node n) := fun v => x (Fin.cons b v)

def site (p : ArrayC n) (x : Config (Node n)) (v : Node n) :=
  ∏ i : Option (Fin n),val (p (v,i)) (read (v,i) x)

theorem toggle_first (b : Bool) (v : Node n) :
    toggle 0 (Fin.cons b v : Node (n+1))=Fin.cons (!b) v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [toggle,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]

theorem toggle_tail (b : Bool) (v : Node n) (i : Fin n) :
    toggle i.succ (Fin.cons b v)=Fin.cons b (toggle i v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [toggle,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _)]

theorem site_split (p : ArrayC (n+1)) (x : Config (Node (n+1))) (b : Bool) (v : Node n) :
    site p x (Fin.cons b v)=
      site (lower p b) (row x b) v *
        val (seam p b v) (spin (row x b v)*spin (row x (!b) v)) := by
  rw [site,Fintype.prod_option,Fin.prod_univ_succ,site,Fintype.prod_option]
  simp only [lower,Option.map,read,toggle_first,toggle_tail,row,seam]
  ring

theorem full (p : ArrayC (n+1)) (x : Config (Node (n+1))) :
    factor read p x =
      factor read (lower p false) (row x false)*factor read (lower p true) (row x true) *
      ∏ v : Node n,val (mul (seam p false v) (seam p true v))
        (spin (row x false v)*spin (row x true v)) := by
  have k {m : ℕ} (q : ArrayC m) (y : Config (Node m)) :
      factor read q y=∏ v,site q y v := by rw [factor,Fintype.prod_prod_type];rfl
  rw [k,k,k,←Equiv.prod_comp (Bridge155.split Bool n),Fintype.prod_prod_type,Fintype.prod_bool]
  change (∏ v : Node n,site p x (Fin.cons true v))*
    (∏ v : Node n,site p x (Fin.cons false v))=_
  simp only [←prod_mul_distrib]
  refine prod_congr rfl (fun v _ => ?_)
  rw [site_split,site_split,val_mul _ _ (x:=spin (row x false v)*spin (row x true v)) (by simp [mul_pow,Pauli149.spin_sq])]
  simp only [Bool.not_true,Bool.not_false]
  rw [mul_comm (spin (row x true v))]
  ring

#print axioms read_lin
#print axioms site_split
#print axioms full
end Fold160
