import Words153Physical
import Words152
import Bridge153Factor
import Mirror150AnchorFold

/-! Even closure of the auxiliary matrix. The observable is arbitrary. -/
open Finset Tile148 Pauli149 Return150 Mirror150 Mirror150.Anchor Words151
open IsingPair150 Bridge153
open scoped Matrix BigOperators
noncomputable section
namespace Words154
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q z α u : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}
variable {A : Mat I}

def even (A : Mat I) : Mat I := fun i j => (A i j+A (rev i) j)/2

theorem even_sym (hs : Aᵀ=A) (flip : ∀ i j, A (rev i) (rev j)=A i j) :
    (even A)ᵀ = even A := by
  ext i j
  rw [Matrix.transpose_apply,even,even,Words153.symmetric_entry hs i j,
    Words153.symmetric_entry hs i (rev j)]
  have k := flip i (rev j)
  rw [twice] at k
  rw [k]

theorem even_eig (he : A *ᵥ h = u • h) (p : ∀ i, h (rev i) = h i) :
    even A *ᵥ h = u • h := by
  funext i
  have f (x : Config I) : ∑ j,A x j*h j=u*h x := congrFun he x
  simp only [Matrix.mulVec,Matrix.dotProduct,even,div_mul_eq_mul_div,←sum_div,
    add_mul,sum_add_distrib,f,p,Pi.smul_apply,smul_eq_mul]
  ring

theorem even_nn (nn : Positive A) : Positive (even A) :=
  fun i j => div_nonneg (add_nonneg (nn i j) (nn (rev i) j)) (by norm_num)

theorem even_mass (hs : Aᵀ=A) (flip : ∀ i j, A (rev i) (rev j)=A i j)
    (nn : Positive A) :
    Matrix.trace (A*A) ≤ 2 * Matrix.trace (even A*even A) := by
  have t := Tile148.gram_trace A
  have p := Tile148.gram_trace (even A)
  rw [hs] at t
  rw [even_sym hs flip] at p
  have r := rev_sum (fun i => ∑ j, A i j ^2)
  rw [t,p]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  rw [two_mul (∑ i, ∑ j,A i j^2)]
  have k : (∑ i, ∑ j,A i j^2) + (∑ i, ∑ j,A (rev i) j^2) ≤
      2*(2*∑ i,∑ j,even A i j^2) := by
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [even]
    nlinarith only [mul_nonneg (nn i j) (nn (rev i) j)]
  rw [r] at k
  exact k

theorem rev_pow (t q : ℝ) (E : Finset (I × I)) (n : ℕ) (i j : Config I) :
    ((T t q E)^n) (rev i) (rev j)=((T t q E)^n) i j := by
  induction n generalizing i with
  | zero =>
    have k : rev i = rev j ↔ i=j :=
      ⟨fun e => by simpa only [twice] using congrArg rev e, congrArg rev⟩
    simp only [pow_zero,Matrix.one_apply,k]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,Matrix.mul_apply,←rev_sum (fun x =>
      T t q E (rev i) x * ((T t q E)^n) x (rev j))]
    simp only [flip_T,ih]

theorem regular (ht : 0<t) (lt : t<1) (hq : 1≤q) (E : Finset (I × I))
    (zp : 0<z) (R m : ℕ) :
    let U := Bridge153.iterate t R m (z • T t q E)
    Uᵀ=U ∧ (∀ i j, U (rev i) (rev j)=U i j) ∧ Positive U := by
  have e := isolated R (List.finRange m) List.mem_finRange (List.nodup_finRange m)
    (T t q E) t q z
  rw [List.length_finRange] at e
  rw [←e]
  refine ⟨?_,?_,?_⟩
  · simp only [compressed,Matrix.transpose_sum,Matrix.transpose_smul,Matrix.transpose_pow,
      Mirror150.symmetric]
  · intro i j
    simp only [compressed,Matrix.sum_apply,Matrix.smul_apply,rev_pow]
  · intro i j
    simp only [compressed,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply sum_nonneg
    intro w _
    exact mul_nonneg (mul_nonneg (pow_nonneg zp.le _) (Words152.physical_pos
      (fun x y => (entry_pos _ _ ht lt hq ∅ x y).le) _ _ _))
      (positive_power (fun x y => (entry_pos _ _ ht lt hq E x y).le) _ i j)


theorem direct_word (n : ℕ) (l : List I) : []∈words (n+1) l := by
  have k (l : List I) (A : Lang (Config I)) (a : []∈A plus plus) :
      []∈run (n+1) A l plus plus := by
    induction l generalizing A with
    | nil => exact a
    | cons i l ih =>
      rw [run]
      apply ih
      rw [narrow,if_pos (by simp [pin,plus]),seek]
      exact mem_union_left _ (by simpa [pin,plus] using a)
  exact k l atom (mem_singleton_self _)

theorem linear_floor (ht : 0<t) (lt : t<1) (hq : 1≤q) (E : Finset (I × I))
    (zp : 0<z) (n m : ℕ) (i j : Config I) :
    z*((1+t)/2)^m * T t q E i j ≤
    Bridge153.iterate t (n+1) m (z • T t q E) i j := by
  have e := isolated (n+1) (List.finRange m) List.mem_finRange (List.nodup_finRange m)
    (T t q E) t q z
  rw [List.length_finRange] at e
  rw [←e]
  have pp : (T (I:=Fin m) t q ∅) plus plus = ((1+t)/2)^m := by
    rw [T,Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp [half,boltzmann,V,edge,spin,plus]
  simp only [compressed,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have k := direct_word n (List.finRange m)
  apply le_trans _ (single_le_sum (f:=fun w => z^travel w *
      weight (T t q ∅) plus plus w * ((T t q E)^travel w) i j) _ k)
  · simp only [travel,List.length_nil,zero_add,pow_one,weight,pp,le_refl]
  · intro w _
    exact mul_nonneg (mul_nonneg (pow_nonneg zp.le _) (Words152.physical_pos
      (fun x y => (entry_pos _ _ ht lt hq ∅ x y).le) _ _ _))
      (positive_power (fun x y => (entry_pos _ _ ht lt hq E x y).le) _ i j)

theorem square_floor (ht : 0<t) (lt : t<1) (hq : 1≤q) (E : Finset (I × I))
    (zp : 0<z) (n m : ℕ) :
    let U := Bridge153.iterate t (n+1) m (z • T t q E)
    (z*((1+t)/2)^m)^2 * Matrix.trace (T t q E*T t q E) ≤
      Matrix.trace (U*U) ∧ Matrix.trace (U*U) ≤ 2*Matrix.trace (even U * even U) := by
  obtain ⟨s,f,a⟩ := regular ht lt hq E zp (n+1) m
  refine ⟨?_,even_mass s f a⟩
  have b := Tile148.gram_trace (T t q E)
  rw [Mirror150.symmetric] at b
  have c := Tile148.gram_trace (Bridge153.iterate t (n+1) m (z • T t q E))
  rw [s] at c
  rw [b,c]
  simp only [mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [←mul_pow]
  exact pow_le_pow_left (mul_nonneg (by positivity) (entry_pos _ _ ht lt hq E i j).le)
    (linear_floor ht lt hq E zp n m i j) _

theorem certificate (ht : 0<t) (lt : t<1) (hq : 1≤q) (eig : PositivePair t q E α h)
    (zp : 0<z) (R m n : ℕ) (up : 0<Bridge153.scalar t R m (z*α))
    {M : Mat I} (hm : ∀ i j,|M i j|≤((T t q E)^n) i j) :
    let U := even (Bridge153.iterate t R m (z • T t q E))
    let W := U*U
    let S := Matrix.trace W
    let F := Matrix.trace (W*W)
    let B := Matrix.trace ((T t q E)^n * W)
    let v := Bridge153.scalar t R m (z*α)
    v^2 ≤ S ∧ v^4 ≤ F ∧ F≤v^2*S ∧ 0<B ∧ 0<F ∧
    |Matrix.trace (M*W)/B-Matrix.trace (M*Words153.proj h)/α^n| ≤ 2*(S^2-F)/F := by
  obtain ⟨s,f,a⟩ := regular ht lt hq E zp R m
  have ev : T t q E *ᵥ h = α • h := funext eig.eigen
  have hu := even_eig (iterate_eigen R m t z ev) (even_state eig ht lt hq)
  have hs : ((T t q E)^n)ᵀ=(T t q E)^n := by rw [Matrix.transpose_pow,Mirror150.symmetric]
  have us := even_sym s f
  have un := even_nn a
  obtain ⟨d,e,b⟩ := Words153.trace_pressure us hu eig.unit eig.positive un
  exact ⟨d,e,b,Words153.trace_ratio hs (Words153.powers eig n) eig.positive hm
    (pow_pos eig.root n) (Words153.power_gram ht.le q E n) us hu eig.unit up un⟩

#print axioms direct_word
#print axioms linear_floor
#print axioms square_floor
#print axioms certificate
#print axioms even_sym
#print axioms even_eig
#print axioms even_mass
#print axioms regular
end Words154

