import Fold152Ising
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I E : Type*} [DecidableEq I] [Fintype I] [Fintype E] [DecidableEq E]
local notation "S" => Finset I

theorem mean_sum (w : S → ℝ) (A : S) (f : I → S → ℝ) :
    mean w (fun P => ∑ i∈A,f i P)=∑ i∈A,mean w (f i) := by
  unfold mean moment
  simp only [mul_sum,←sum_div]
  rw [sum_comm]

theorem diag_fkg {w : S → ℝ} (hw : ∀ P,0<w P) (lat : Lattice w)
    (f g : I → S → ℝ) (pf : ∀ i P,0≤f i P) (pg : ∀ i P,0≤g i P)
    (mf : ∀ i,Monotone (f i)) (mg : ∀ i,Antitone (g i))
    (dis : ∀ i P,f i P*g i P=0) (A : S) :
    mean w (fun P => (∑ i∈A,f i P)*(∑ i∈A,g i P))+
        (∑ i∈A,mean w (f i)*mean w (g i)) ≤
      mean w (fun P => ∑ i∈A,f i P)*mean w (fun P => ∑ i∈A,g i P) := by
  let G := fun P => ∑ j∈A,g j P
  have one (i) (hi : i∈A) :
      mean w (fun P => f i P*G P)+mean w (f i)*mean w (g i)≤mean w (f i)*mean w G := by
    let r := fun P => ∑ j∈A.erase i,g j P
    have hp (P) : 0≤r P := sum_nonneg (fun j _ => pg j P)
    have hm : Antitone r := fun _ _ pq => sum_le_sum (fun j _ => mg j pq)
    have p := reverse_fkg hw lat (pf i) hp (mf i) hm
    have q (P) : r P+g i P=G P := sum_erase_add _ _ hi
    have s : mean w G=mean w r+mean w (g i) := by
      unfold mean moment
      simp only [←q,mul_add,sum_add_distrib,add_div]
    have e : (fun P => f i P*G P)=(fun P => f i P*r P) := by
      funext P
      simp only [←q,mul_add,dis,add_zero]
    rw [e,s,mul_add]
    exact add_le_add_right p _
  have p := sum_le_sum one
  rw [sum_add_distrib,←sum_mul] at p
  simp only [sum_mul,mean_sum]
  simp only [sum_mul,mean_sum,G] at p
  exact p

theorem side_total (a : S → S → ℝ) (A P : S) :
    side a A P = ∑ i∈A,side a {i} P := by
  unfold side
  simp only [mean_mag]
  have e : A∩P = A.filter (· ∈ P) := by ext; simp
  rw [e,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i∈P <;> simp [h]

theorem other_total (b : S → S → ℝ) (A P : S) :
    other b A P = ∑ i∈A,other b {i} P := by
  unfold other
  simp only [mean_mag]
  have e : A∩Pᶜ = A.filter (· ∈ Pᶜ) := by ext; simp
  rw [e,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i∈P <;> simp [h]

theorem side_orth (a b : S → S → ℝ) (i : I) (P : S) :
    side a {i} P*other b {i} P=0 := by
  by_cases e : i∈P <;> simp [side,other,mean_mag,e]

variable {H u : Finset I → ℝ} {a b : Finset I → Finset I → ℝ}

theorem Split.square (h : Split H u a b) (A : S) :
    (mean H (mag A)^2-mean u (mag A)^2)/2 =
      2*(mean (colors a b) (side a A)*mean (colors a b) (other b A)) := by
  have q := congrArg₂ (· * ·) (h.plus A) (h.minus A)
  dsimp only at q
  linarith only [q]

theorem Split.diagonal (h : Split H u a b) (ha : ∀ P, Good (a P)) (hb : ∀ P, Good (b P))
    (lat : Lattice (colors a b)) (A : S) (evenA : chi A univ=1)
    (ma : ∀ i, Monotone (side a {i})) (mb : ∀ i, Antitone (other b {i})) :
    mean H (chi A)-mean u (chi A)+
      (∑ i∈A,(mean H (spin i)^2-mean u (spin i)^2)/2) ≤
      (mean H (mag A)^2-mean u (mag A)^2)/2 := by
  have ap (i : I) (P : S) : 0≤side a {i} P := (ha P).toFerro.mean_pos (mag_cone _)
  have bp (i : I) (P : S) : 0≤other b {i} P := (hb P).toFerro.mean_pos (mag_cone _)
  have q := diag_fkg h.pos lat (fun i => side a {i}) (fun i => other b {i})
    ap bp ma mb (side_orth a b) A
  simp only [←side_total,←other_total] at q
  have g := mean_mono h.pos (fun P => (bound_point ha hb A P evenA).2)
  rw [mean_scale] at g
  have r (i) : (mean H (spin i)^2-mean u (spin i)^2)/2 =
      2*(mean (colors a b) (side a {i})*mean (colors a b) (other b {i})) := by
    simpa [mean_mag] using h.square {i}
  rw [h.gap,h.square]
  simp only [r,←mul_sum]
  refine le_trans (add_le_add_right g _) ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left q (by norm_num)

theorem ising_diagonal (t : E → Term I) (A : S) (evenA : Even A.card) :
    mean (system t true) (chi A)-mean (system t false) (chi A)+
      (∑ i∈A,(mean (system t true) (spin i)^2-mean (system t false) (spin i)^2)/2) ≤
      ((∑ i∈A,mean (system t true) (spin i))^2-(∑ i∈A,mean (system t false) (spin i))^2)/2 := by
  have p : chi A univ=1 := by
    simp only [chi,spin,mem_univ,if_true,prod_const]
    exact evenA.neg_one_pow
  have vf := fun e => (Term.copy_good true (t e)).toFactor
  have wf := fun e => (Term.copy_good false (t e)).toFactor
  let T := fun e => (t e).sites
  rw [←mean_mag,←mean_mag]
  exact (ising_split t).diagonal (fun _ => Good.block (fun e => Term.copy_good true (t e)) _)
    (fun _ => Good.block (fun e => Term.copy_good false (t e)) _) (color_lat vf wf T) A p
    (fun i => side_inc vf T {i}) (fun i _ _ le => side_inc wf T {i} (compl_le_compl le))

theorem ising_pair (t : E → Term I) (i j : I) (ne : i≠j) :
    mean (system t true) (chi {i,j})-mean (system t false) (chi {i,j}) ≤
      mean (system t true) (spin i)*mean (system t true) (spin j)-
      mean (system t false) (spin i)*mean (system t false) (spin j) := by
  have p := ising_diagonal t {i,j} (by simp [ne])
  simp only [sum_insert (show i∉({j}:S) from by simp [ne]),sum_singleton] at p
  linarith only [p]

#print axioms diag_fkg
#print axioms ising_diagonal
#print axioms ising_pair
end Fold152
