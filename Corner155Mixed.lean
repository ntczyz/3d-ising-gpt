import Corner155Net
open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154.Mixed.End
variable {X J I Y : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] [Fintype Y]
variable {W : Sq X} {A : X → Sq J} {P : Y → X → ℝ} {v : X → J → ℝ}
variable {t : ℝ} {n : ℕ}
local notation "Family" => Y → List X → ℝ

def read (W : Sq X) (A : X → Sq J) (v : X → J → ℝ) (a : X → ℝ) (n : ℕ) :=
  ∑ i,a i • observed (transfer W A) i (Function.uncurry v) n

def syst (W : Sq X) (P : Y → X → ℝ) (A : X → Sq J) (v : X → J → ℝ)
    (a : X → ℝ) (n : ℕ) (c : Family) : Prop :=
  read W A v a (n+1) =
    ∑ s,∑ d∈range n,poly A (c s) (d+1) *ᵥ read W A v (P s) (n-d)

theorem readout (W : Sq X) (A : X → Sq J) (v : X → J → ℝ) (a : X → ℝ) (n : ℕ) :
    net W A (fun i => Matrix.diagonal (v i)) n (action W a) *ᵥ (fun _ => (1:ℝ)) = read W A v a (n+1) := by
  have k : net W A (fun i => Matrix.diagonal (v i)) n (action W a) =
      ∑ i,a i • walk W A (fun i => Matrix.diagonal (v i)) (n+1) i := by
    simp only [net,train,action,Finset.sum_smul,walk,Finset.smul_sum,smul_smul]
    rw [sum_comm]
  rw [k,sum_action]
  have diag (i : X) : Matrix.diagonal (v i) *ᵥ (fun _ => (1:ℝ)) = v i := by
    funext x
    simp [Matrix.mulVec,Matrix.dotProduct,Matrix.diagonal_apply]
  simp only [scale_action,Corner155.walk_action,read,diag]
  rfl

theorem necessary (free : Corner155.LastFree A v n) {a : X → ℝ} {c : Family}
    (e : syst W P A v a n c) :
    ∀ w, coefficient W (fun y => action W (P y)) n (action W a) c w=0 := by
  let R := fun y => action W (P y)
  have h : gap W A (fun i => Matrix.diagonal (v i)) R n (action W a) c *ᵥ (fun _ => (1:ℝ)) = 0 := by
    rw [gap,sub_action,readout,fit,sum_action,e,sub_eq_zero]
    apply sum_congr rfl
    intro y _
    rw [sum_action]
    apply sum_congr rfl
    intro d hd
    have k := mem_range.mp hd
    rw [←Matrix.mulVec_mulVec,readout,show n-1-d+1=n-d by omega]
  rw [expanded,sum_action] at h
  have diag (i : X) : Matrix.diagonal (v i) *ᵥ (fun _ => (1:ℝ)) = v i := by
    funext x
    simp [Matrix.mulVec,Matrix.dotProduct,Matrix.diagonal_apply]
  simp only [scale_action,←Matrix.mulVec_mulVec,diag] at h
  exact free _ h

theorem target {P : Y → Config I → ℝ} {v : Config I → J → ℝ} {A : Config I → Sq J}
    (small : 2*Fintype.card Y < Fintype.card (Config I))
    (free : Corner155.LastFree A v n) (ht : 0<t) (lt : t<1)
    {a : Config I → ℝ} (pos : ∀ i,0≤a i) (nz : a≠0) :
    ¬∃ c, syst (V t) P A v a n c := by
  rintro ⟨c,h⟩
  let R := fun y => action (V t) (P y)
  obtain ⟨i,hi⟩ := nonempty t R small
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
  have p : 0<action (V t) a i :=
    sum_pos' (fun j _ => mul_nonneg (pos j) (vertical_pos _ ht lt j i).le)
      ⟨k,mem_univ k,mul_pos (lt_of_le_of_ne (pos k) (Ne.symm hk)) (vertical_pos _ ht lt k i)⟩
  obtain ⟨w,u⟩ := survives (support ht R) n _ c i hi p.ne'
  exact u (necessary free h w)

theorem all_targets {P : Y → Config I → ℝ} {v : Config I → J → ℝ} {A : Config I → Sq J}
    (small : 2*Fintype.card Y < Fintype.card (Config I))
    (free : Corner155.LastFree A v n) (ht : 0<t) (lt : t<1) (nz : ∃ y,P y≠0) :
    ¬∀ y,∃ c, syst (V t) P A v (P y) n c := by
  intro h
  let R := fun y => action (V t) (P y)
  have vanished (i : Config I) (hi : reach t R i) (y : Y) : R y i=0 := by
    by_contra k
    obtain ⟨c,e⟩ := h y
    obtain ⟨w,g⟩ := survives (support ht R) n _ c i hi k
    exact g (necessary free e w)
  obtain ⟨i,hi⟩ := nonempty t R small
  obtain ⟨y,p⟩ := nz
  obtain ⟨c,e⟩ := h y
  obtain ⟨j,bj⟩ := Function.ne_iff.mp (action_nonzero ht p)
  change R y j ≠ 0 at bj
  have k : ∀ w, coefficient (V t) R n (R y) c w=0 := necessary free e
  clear free e
  cases n with
  | zero => exact bj (k (fun _ => j))
  | succ m =>
    have p : advance (V t) R (R y) c j i ≠ 0 := by
      simp only [advance,vanished i hi,mul_zero,sum_const_zero,sub_zero]
      exact mul_ne_zero bj (vertical_pos _ ht lt j i).ne'
    obtain ⟨w,g⟩ := survives (support ht R) m _ (trim c j) i hi p
    exact g (by simpa only [coefficient,Fin.cons_zero,Fin.tail_cons] using k (Fin.cons j w))

#print axioms readout
#print axioms necessary
#print axioms target
#print axioms all_targets
end Channel154.Mixed.End
