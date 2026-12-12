import Piece154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {H n : ℕ} {t : ℝ}
variable {X A B C : Mat I}

theorem split_zero (q : Quiet A C) (r : Quiet B C) (u : Loud X C)
    (e : A+X*B=0) : A=0 ∧ B=0 := by
  have h : bracket (A+X*B) C = bracket X C * B := by
    unfold Quiet at q r
    rw [bracket,bracket,add_mul,mul_add,q,add_sub_add_left_eq_sub,sub_mul,
      mul_assoc X B C,r]
    simp only [mul_assoc]
  rw [e,bracket,zero_mul,mul_zero,sub_self] at h
  have m : B=0 := (show IsUnit (bracket X C) from u).mul_left_cancel
    (h.symm.trans (mul_zero _).symm)
  rw [m,mul_zero,add_zero] at e
  exact ⟨e,m⟩

theorem take_sign {U : Type*} [Fintype U] (ht : 0<t) (v : U → Mat I) (p : U → Bool)
    (a : ∑ i,v i=0) (b : ∑ i,(t*spin (p i)) • v i=0) (c : Bool) :
    ∑ i,(if p i=c then v i else 0)=0 := by
  have k (i) : (if p i=c then v i else 0) =
      (1/2:ℝ) • v i+(spin c/(2*t)) • ((t*spin (p i)) • v i) := by
    rw [smul_smul,←add_smul]
    have m : (1/2:ℝ)+spin c/(2*t)*(t*spin (p i))=(if p i=c then 1 else 0) := by
      cases c <;> cases p i <;> norm_num [spin] <;> field_simp <;> ring
    rw [m]
    split <;> simp
  simp only [k,sum_add_distrib,←Finset.smul_sum,a,b,smul_zero,zero_add]

theorem one_bit (ht : 0<t) (lt : t<1) (E : Finset (I×I)) (depth : n≤H)
    {S : Finset I} {i : I} (hi : i∉S)
    (Y : Config I → Mat (Site I H))
    (q : ∀ b j, Quiet (Y b) (P (j,⟨n,by omega⟩)))
    (e : ∑ b,piece t H E n (insert i S) b * Y b=0) (c : Bool) :
    ∑ b,piece t H E n S b * (if b i=c then Y b else 0) = 0 := by
  let v := fun b => piece t H E n S b * Y b
  let X := pulse t H E i n
  let C := P ((i,⟨n,by omega⟩) : Site I H)
  have qv (b : Config I) : Quiet (v b) C := by
    refine Quiet.mul (piece_quiet ht lt E _ _ _ ?_) (q b i)
    exact fun j hj => Or.inr ⟨rfl,fun g => hi ((show j=i from g) ▸ hj)⟩
  have h (b : Config I) : piece t H E n (insert i S) b * Y b =
      v b + X*((t*spin (b i)) • v b) := by
    dsimp only [v,X]
    rw [grow ht lt H E n hi b,add_mul,smul_mul_assoc,mul_assoc,mul_smul_comm]
  simp only [h,sum_add_distrib,←Finset.mul_sum] at e
  have a := Quiet.sum univ v (fun b _ => qv b)
  have r := Quiet.sum univ (fun b => (t*spin (b i)) • v b)
    (fun b _ => (qv b).smul _)
  obtain ⟨zero,k⟩ := split_zero a r (loud_cone ht lt E i n depth) e
  exact (sum_congr rfl fun b _ => by
    split <;> simp [v]).trans (take_sign ht v (fun b => b i) zero k c)

theorem separate (ht : 0<t) (lt : t<1) (E : Finset (I×I)) (depth : n≤H)
    (S : Finset I) (Y : Config I → Mat (Site I H))
    (q : ∀ b j, Quiet (Y b) (P (j,⟨n,by omega⟩)))
    (e : ∑ b,piece t H E n S b * Y b=0) (c : Config I) :
    ∑ b,(if ∀ i ∈ S,b i=c i then Y b else 0)=0 := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    simp only [piece_zero ht lt,one_mul] at e
    simpa using e
  | @insert i S hi ih =>
    let v := fun b : Config I => if b i=c i then Y b else 0
    have h (b j) : Quiet (v b) (P ((j,⟨n,by omega⟩) : Site I H)) := by
      dsimp only [v]
      split
      · exact q _ _
      · simp [Quiet]
    have k := ih v h (one_bit ht lt E depth hi Y q e (c i))
    refine Eq.trans ?_ k
    refine sum_congr rfl fun b _ => ?_
    by_cases g : b i=c i <;> simp [v,g]

theorem isolate (ht : 0<t) (lt : t<1) (E : Finset (I×I)) (depth : n≤H)
    (Y : Config I → Mat (Site I H))
    (q : ∀ b j, Quiet (Y b) (P (j,⟨n,by omega⟩)))
    (e : ∑ b,piece t H E n univ b * Y b=0) (c : Config I) :
    Y c=0 := by
  have a := separate ht lt E depth univ Y q e c
  have f (b : Config I) : (∀ i ∈ (univ : Finset I), b i=c i) ↔ b=c :=
    ⟨fun h => funext fun i => h i (mem_univ _),fun k i _ => congrFun k i⟩
  simp only [f] at a
  simpa using a

#print axioms split_zero
#print axioms take_sign
#print axioms isolate
end Contact154
