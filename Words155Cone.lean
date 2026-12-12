import Words155Form
open Finset Mirror150 Bridge155 Filter
open scoped Matrix BigOperators Topology
noncomputable section
namespace Words155
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {M : Sq X} {h : X → ℝ} {α : ℝ}

structure Pair (M : Sq X) (h : X → ℝ) (α : ℝ) : Prop where
  ap : 0<α
  pos : ∀ i,0<h i
  eigen : ∀ i,∑ j,M i j*h j=α*h i

def PF (D : X → ℝ) (V : Sq X) (n : ℕ) (h : Line X n → ℝ) (α : ℝ) :=
  Pair (strip D V n) h α

theorem lower_atom (p : Pair M h α) (mp : ∀ i j,0<M i j) (o : X) :
    ∃ r : ℝ,0<r ∧ r≤1 ∧ ∀ i,r*(α*h i)≤M i o*h o := by
  let f := fun i => (M i o*h o)/(α*h i)
  obtain ⟨i,_,k⟩ := exists_min_image univ f ⟨o,mem_univ _⟩
  have a : 0<f i := div_pos (mul_pos (mp i o) (p.pos o)) (mul_pos p.ap (p.pos i))
  exact ⟨min (f i) 1,lt_min a one_pos,min_le_right _ _,fun j =>
    (le_div_iff (mul_pos p.ap (p.pos j))).mp ((min_le_left _ _).trans (k j (mem_univ _)))⟩

theorem better (p : Pair M h α) (mp : ∀ i j,0<M i j)
    (o : X) {r d : ℝ} (rp : 0<r) (rl : r≤1) (dp : 0≤d)
    (atom : ∀ i,r*(α*h i)≤M i o*h o)
    {f : X → ℝ} (hf : ∀ i,h i≤f i ∧ f i≤(1+d)*h i) :
    ∃ c : ℝ,0<c ∧ ∀ i,h i ≤ (c • (M *ᵥ f)) i ∧
      (c • (M *ᵥ f)) i ≤ (1+(1-r)*d)*h i := by
  let δ := (f o-h o)/(h o)
  have op := p.pos o
  have np : 0≤δ := div_nonneg (sub_nonneg.mpr (hf o).1) op.le
  have ek : δ*h o=f o-h o := div_mul_cancel₀ _ op.ne'
  have small : δ≤d := (div_le_iff op).mpr (by linarith only [(hf o).2])
  have ap := p.ap
  have cp : 0<α*(1+r*δ) := by positivity
  refine ⟨_,inv_pos.mpr cp,fun i => ?_⟩
  have lo := single_le_sum (s:=univ) (f:=fun j => M i j*(f j-h j))
    (fun j _ => mul_nonneg (mp i j).le (sub_nonneg.mpr (hf j).1)) (mem_univ o)
  have hi := single_le_sum (s:=univ) (f:=fun j => M i j*((1+d)*h j-f j))
    (fun j _ => mul_nonneg (mp i j).le (sub_nonneg.mpr (hf j).2)) (mem_univ o)
  simp only [mul_sub,sum_sub_distrib,mul_left_comm _ (1+d),←mul_sum,p.eigen] at lo hi
  have hi' := mul_le_mul_of_nonneg_right (atom i) (sub_nonneg.mpr small)
  have lo' := mul_le_mul_of_nonneg_right (atom i) np
  have eq := congrArg (fun s => M i o*s) ek
  dsimp only at eq
  have slack := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ap.le rp.le) np)
    (mul_nonneg (sub_nonneg.mpr rl) dp)) (p.pos i).le
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,Matrix.dotProduct]
  rw [inv_mul_eq_div,le_div_iff cp,div_le_iff cp]
  constructor
  · linarith only [lo,lo',eq]
  · linarith only [hi,hi',eq,slack]

theorem approximate [Nonempty X] (p : Pair M h α) (mp : ∀ i j,0<M i j)
    {C : (X → ℝ) → Prop} (base : C (fun _ => 1))
    (scale : ∀ f,C f → ∀ c : ℝ,0<c → C (c • f)) (step : ∀ f,C f → C (M *ᵥ f)) :
    ∃ f : ℕ → X → ℝ,(∀ n,C (f n)) ∧ ∀ i,Tendsto (fun n => f n i) atTop (𝓝 (h i)) := by
  let o := Classical.arbitrary X
  obtain ⟨j,_,mj⟩ := exists_max_image univ h ⟨o,mem_univ _⟩
  obtain ⟨k,_,mk⟩ := exists_min_image univ h ⟨o,mem_univ _⟩
  let d := h j/h k
  have dp : 0<d := div_pos (p.pos _) (p.pos _)
  obtain ⟨r,rp,rl,atom⟩ := lower_atom p mp o
  have approx (n : ℕ) : ∃ f,C f ∧ ∀ i,h i≤f i ∧ f i≤(1+(1-r)^n*d)*h i := by
    induction n with
    | zero =>
      refine ⟨_,scale _ base (h j) (p.pos _),fun i => ?_⟩
      simp only [pow_zero,one_mul,Pi.smul_apply,smul_eq_mul,mul_one]
      refine ⟨mj i (mem_univ _),?_⟩
      have e : h j=d*h k := (div_mul_cancel₀ _ (p.pos k).ne').symm
      linarith only [e,p.pos i,mul_le_mul_of_nonneg_left (mk i (mem_univ _)) dp.le]
    | succ n ih =>
      obtain ⟨f,hf,b⟩ := ih
      have dn := mul_nonneg (pow_nonneg (sub_nonneg.mpr rl) n) dp.le
      obtain ⟨c,cp,k⟩ := better p mp o rp rl dn atom b
      rw [pow_succ',mul_assoc]
      exact ⟨_,scale _ (step _ hf) c cp,k⟩
  choose f hf b using approx
  refine ⟨f,hf,fun i => ?_⟩
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr rl) (sub_lt_self 1 rp)
  have lim : Tendsto (fun n : ℕ => (1+(1-r)^n*d)*h i) atTop (𝓝 (h i)) := by
    simpa only [zero_mul,add_zero,one_mul] using ((z.mul_const d).const_add 1).mul_const (h i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => (b n i).1) (fun n => (b n i).2)


theorem psd_limit {f : ℕ → Sq X} {H : Sq X} (p : ∀ n,PSD (f n))
    (lim : ∀ i j,Tendsto (fun n => f n i j) atTop (𝓝 (H i j))) : PSD H := by
  constructor
  · ext i j
    rw [Matrix.transpose_apply]
    have k (n : ℕ) : f n j i=f n i j := congrArg (fun A : Sq X => A i j) (p n).1
    exact tendsto_nhds_unique (lim j i) (by simp only [k]; exact lim i j)
  · intro v
    have a : Tendsto (fun n => form (f n) v) atTop (𝓝 (form H v)) := by
      simp only [form,Matrix.mulVec,Matrix.dotProduct]
      apply tendsto_finset_sum
      intro i _
      apply Tendsto.const_mul
      apply tendsto_finset_sum
      intro j _
      exact (lim i j).mul_const _
    exact ge_of_tendsto' a (fun n => (p n).2 _)

theorem psd_one : PSD (fun _ _ : X => (1:ℝ)) := by
  constructor
  · rfl
  · intro v
    simp only [form,Matrix.mulVec,Matrix.dotProduct,one_mul,←sum_mul]
    exact mul_self_nonneg _

theorem strip_pos (D : X → ℝ) (V : Sq X) (ok : Valid D V)
    (n : ℕ) (i j : Line X n) : 0 < strip D V n i j := by
  cases n with
  | zero => exact one_pos
  | succ n =>
    apply mul_pos (mul_pos (ok.d _) (ok.v _ _))
    exact prod_pos (fun _ _ => mul_pos (mul_pos (ok.d _) (ok.v _ _)) (ok.v _ _))

#print axioms psd_limit
#print axioms strip_pos
#print axioms better
#print axioms approximate
end Words155

