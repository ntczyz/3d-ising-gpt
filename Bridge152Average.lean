import Bridge152Cycle
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Words151Rank Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} {u w : List I} {A : Finset I}

abbrev Test (I : Type*) := ∀ m, Fin (m+1) → States m I → ℝ
abbrev Path (I : Type*) := List (Config I)

def read (F : ∀ m, States m I → ℝ) (p : Path I) :=
  F (p.length-1) (extract (p.length-1+1) p)

theorem read_track (F : ∀ m, States m I → ℝ) (x : States m I) :
    read F (track x)=F m x := by
  have len : (track x).length-1=m := by simp [track]
  have e : extract (m+1) (track x) = x := by
    funext i
    have h : i.1.val < (List.ofFn (slice x)).length := by
      rw [List.length_ofFn]
      exact i.1.isLt
    rw [extract,track,dif_pos h,List.get_ofFn]
    rfl
  rw [read,len,e]

def joint (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (b : ℕ) (A : Finset I) (f : Test I) :=
  read (fun m => obs (torus t q ht lt hq E m) b A (f m))

theorem fixed_weight (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (R k : ℕ) (l : List I) (m : ℕ) (z : ℝ) (F : Path I → ℝ) :
    (∑ p ∈ (pack plus (words R l) (k+1)).filter (fun p => p.length=m+1),
      law (T t q E) z p * F p) =
    z^(m+1) * ∑ x ∈ kept R (k+1) l m, W (torus t q ht lt hq E m) x * F (track x) := by
  classical
  rw [←fixed_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  have h : good l R (k+1) x := (mem_filter.mp hx).2
  simp only [Fold151Rank.law,actual h t q ht lt hq E,mul_assoc,
    show (track x).length=m+1 by simp [track]]

theorem by_period (all : ∀ i, i ∈ u++w) (skip : ∀ i ∈ A, i ∉ u)
    (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (R k m : ℕ) {z : ℝ} (hz : 0≤z)
    (b : ℕ) {f : Test I} (hf : ∀ m s x, |f m s x|≤1) :
    let X := (pack plus (words R (u++w)) (k+1)).filter (fun p => p.length=m+1)
    |∑ p ∈ X, law (T t q E) z p * joint t q ht lt hq E b A f p| ≤
      2 * b * ∑ p ∈ X, law (T t q E) z p * bill (hit u) p := by
  dsimp only
  rw [fixed_weight t q ht lt hq,fixed_weight t q ht lt hq,abs_mul,abs_of_nonneg (pow_nonneg hz _),
    mul_left_comm (2*(b:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  simp only [joint,read_track]
  exact all_starts all skip _ _ _ _ (hf m)

theorem total_estimate (all : ∀ i, i ∈ u++w) (skip : ∀ i ∈ A, i ∉ u)
    (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (R k : ℕ) {z : ℝ} (hz : 0≤z)
    (b : ℕ) {f : Test I} (hf : ∀ m s x, |f m s x|≤1) :
    |total (T t q E) z R (u++w) (k+1) (joint t q ht lt hq E b A f)| ≤
      2 * b * total (T t q E) z R (u++w) (k+1) (bill (hit u)) := by
  let N := (k+1)*R^(u++w).length
  have len (p : Path I) (hp : p ∈ pack plus (words R (u++w)) (k+1)) :
      1≤p.length ∧ p.length≤N := by
    obtain ⟨a,c⟩ := pack_bound R (u++w) _ _ hp
    exact ⟨by omega,c⟩
  rw [total,total,by_length _ N _ len,
      by_length _ N (fun p => law (T t q E) z p * bill (hit u) p) len,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum (fun m _ => by_period all skip _ _ ht lt hq E R k m hz b hf)

#print axioms read_track
#print axioms fixed_weight
#print axioms by_period
#print axioms total_estimate
end Bridge152
