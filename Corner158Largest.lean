import Corner158Sector
open Finset Tile148 Mirror150 Bridge155 Corner156 Flip158 Bridge158
open scoped Matrix BigOperators
noncomputable section
namespace Corner158
variable {n : ℕ} {t α β : ℝ}

theorem max_real {X : Type*} [Fintype X] [Nonempty X] {M : Sq X} {h v : X → ℝ}
    (p : Words155.Pair M h α) (pos : ∀ i j,0<M i j) (ne : v≠0) (e : M *ᵥ v=β • v) :
    |β|≤α := by
  let f := fun i => |v i|/h i
  obtain ⟨i,_,k⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨j,nz⟩ := Function.ne_iff.mp ne
  have fi : 0<f i := (div_pos (abs_pos.mpr nz) (p.pos j)).trans_le (k j (mem_univ _))
  have z : f i*h i=|v i| := div_mul_cancel₀ _ (p.pos _).ne'
  apply le_of_mul_le_mul_right _ (show 0 < |v i| by rw [←z]; exact mul_pos fi (p.pos i))
  calc
    _ = |∑ j,M i j*v j| := by
      rw [←abs_mul]
      exact congrArg _ (congrFun e i).symm
    _ ≤ ∑ j,|M i j*v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,f i*(M i j*h j) := by
      refine sum_le_sum (fun j _ => ?_)
      rw [abs_mul,abs_of_pos (pos i j),mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((div_le_iff (p.pos j)).mp (k j (mem_univ j))) (pos i j).le
    _ = α*|v i| := by rw [←mul_sum,p.eigen,mul_left_comm,z]

def extend (c : U) (v : (sector c n) → ℝ) : L n → ℝ :=
  fun w => if e : w∈sector c n then v ⟨w,e⟩ else 0

theorem lift_block (c : U) (t : ℝ) (v : (sector c n) → ℝ) :
    rep (dressed t F c n) *ᵥ extend c v=extend c (block t c n *ᵥ v) := by
  funext w
  let M := rep (dressed t F c n)
  let g := fun x => M w x * extend c v x
  have k : ∑ x,g x=∑ x : sector c n, g x.val := by
    rw [←Finset.sum_subtype (sector c n) (fun _ => Iff.rfl) g]
    symm
    exact sum_subset (subset_univ _) (fun x _ b => by simp [g,extend,b])
  change (∑ x,g x)=_
  rw [k,extend]
  split
  · rename_i j
    change _ = ∑ x : sector c n,M w x.val*v x
    apply sum_congr rfl
    intro x _
    simp only [g,extend,dif_pos x.property]
  · rename_i j
    refine sum_eq_zero (fun x _ => ?_)
    have p : eigen (A c) w≠eigen (A c) x.val := by
      rw [(sector_mem _ _).mp x.property]
      exact (sector_mem _ _).not.mp j
    change rep (dressed t F c n) w x.val*_ = _
    rw [off (dressed_comm t c n) p,zero_mul]

theorem largest (ht : 0<t) (lt : t<1) (c : U) {h : L n → ℝ}
    (p : Words155.Pair (dressed t F c n) h α)
    {v : (sector c n) → ℝ} (ne : v ≠ 0) (eq : block t c n *ᵥ v=β • v) :
    |β|≤α := by
  let x := extend c v
  have e : rep (dressed t F c n) *ᵥ x=β • x := by
    rw [show x=extend c v from rfl,lift_block,eq]
    funext i
    by_cases a : i∈sector c n <;> simp [extend,a]
  have b : back n *ᵥ (basis n *ᵥ x)=x := by
    rw [Matrix.mulVec_mulVec,back,Bridge158.inverse,Matrix.one_mulVec]
  apply max_real p (Words156.dressed_pos ht lt F c n) (v:=basis n *ᵥ x)
  · intro z
    rw [z,Matrix.mulVec_zero] at b
    apply ne
    funext w
    have k := congrFun b.symm w.val
    simpa only [x,extend,dif_pos w.property] using k
  · rw [←b] at e
    rw [lift,b] at e
    have z := congrArg (fun u => basis n *ᵥ u) e
    dsimp only at z
    rw [restore,Matrix.mulVec_smul] at z
    exact z

#print axioms max_real
#print axioms lift_block
#print axioms largest
end Corner158
