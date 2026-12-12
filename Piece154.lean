import Normal154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {H n : ℕ} {t : ℝ}
variable {A B C : Mat I}

theorem Quiet.mul (p : Quiet A C) (q : Quiet B C) : Quiet (A*B) C := by
  unfold Quiet at *
  rw [mul_assoc,q,←mul_assoc,p,mul_assoc]

theorem Quiet.add (p : Quiet A C) (q : Quiet B C) : Quiet (A+B) C := by
  unfold Quiet at *
  rw [add_mul,mul_add,p,q]

theorem Quiet.smul (p : Quiet A C) (r : ℝ) : Quiet (r • A) C := by
  unfold Quiet at *
  rw [smul_mul_assoc,mul_smul_comm,p]

theorem Quiet.sum {U : Type*} (S : Finset U) (f : U → Mat I)
    (h : ∀ u ∈ S, Quiet (f u) C) : Quiet (∑ u ∈ S,f u) C := by
  unfold Quiet at *
  rw [Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl h

def factor (t : ℝ) (H : ℕ) (S : Finset I) (b : Config I) : Mat (Site I H) :=
  diagonal fun x => ∏ i ∈ S,(1+t*spin (b i)*spin (x (face H i)))

def piece (t : ℝ) (H : ℕ) (E : Finset (I×I)) (n : ℕ) (S : Finset I) (b : Config I) :=
  move t (slab H E) n (factor t H S b)

theorem pulse_move (t : ℝ) (H : ℕ) (E : Finset (I×I)) (n : ℕ) (i : I) :
    move t (slab H E) n (Z (face H i))=pulse t H E i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [move,ih,pulse]

theorem grow_factor (t : ℝ) (H : ℕ) {S : Finset I} {i : I} (hi : i∉S) (b : Config I) :
    factor t H (insert i S) b = factor t H S b +
      (t*spin (b i)) • (Z (face H i)*factor t H S b) := by
  ext x y
  by_cases f : x=y
  · subst y
    simp [factor,Z,diagonal_mul_diagonal,prod_insert hi]
    ring
  · simp [factor,Z,diagonal_mul_diagonal,f,diagonal_apply_ne]

theorem grow (ht : 0<t) (lt : t<1) (H : ℕ) (E : Finset (I×I)) (n : ℕ)
    {S : Finset I} {i : I} (hi : i∉S) (b : Config I) :
    piece t H E n (insert i S) b = piece t H E n S b +
      (t*spin (b i)) • (pulse t H E i n*piece t H E n S b) := by
  unfold piece
  rw [grow_factor _ _ hi,move_add,move_smul,move_mul ht lt,pulse_move]

theorem piece_zero (ht : 0<t) (lt : t<1) (H : ℕ) (E : Finset (I×I))
    (n : ℕ) (b : Config I) : piece t H E n ∅ b=1 := by
  have e : factor t H ∅ b=1 := by simp [factor]
  rw [piece,e,move_one ht lt]

theorem piece_quiet (ht : 0<t) (lt : t<1) (E : Finset (I×I))
    (S : Finset I) (b : Config I) (x : Site I H) (h : ∀ i ∈ S, region i n x) :
    Quiet (piece t H E n S b) (P x) := by
  induction S using Finset.induction_on with
  | empty => rw [piece_zero ht lt,Quiet,one_mul,mul_one]
  | @insert i S hi ih =>
    have q := ih (fun j hj => h j (mem_insert_of_mem hj))
    have a := (quiet_cone ht lt E i n x).2 (h i (mem_insert_self ..))
    rw [grow ht lt H E n hi b]
    exact q.add ((a.mul q).smul _)

def D (t : ℝ) (H : ℕ) (E : Finset (I×I)) (b : Config I) :=
  plane t E b • factor t H univ b

theorem attach_eq (t : ℝ) (H : ℕ) (E F : Finset (I×I)) :
    Channel154.attach t E (slab H F) (face H) =
      fun b => forward t (slab H F) * D t H E b := by
  funext b
  unfold Channel154.attach D factor
  congr 1
  ext x y
  by_cases h : x=y
  · subst y
    simp
  · simp [h,Matrix.diagonal_apply_ne]

theorem past_quiet (ht : 0<t) (lt : t<1) (E F : Finset (I×I))
    (n : ℕ) (w : Fin n → Config I) (x : Site I H) (p : n≤x.2.val) :
    Quiet (normalized t (slab H F) (D t H E) n w) (P x) := by
  induction n with
  | zero => simp [normalized,Quiet]
  | succ n ih =>
    rw [normalized,D,move_smul]
    apply Quiet.mul _ (ih _ (Nat.le_of_succ_le p))
    exact (piece_quiet ht lt F univ _ x (n:=n) (fun _ _ => Or.inl p)).smul _

#print axioms grow
#print axioms attach_eq
#print axioms past_quiet
end Contact154
