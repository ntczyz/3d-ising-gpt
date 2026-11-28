import InfiniteStar105
namespace ThermalSeries105
open BigOperators Finset Filter AllSources105 InfiniteStar105 GraphSources105 GibbsMono105 CoreBox105
open Sparse57 (Point)
open Incident102 (Edge)
noncomputable section
attribute [local instance] Classical.propDecidable
def live (s : A) := ∃ v : Point,Odd (s.pow v)
def active (s : A) (h : live s) := Degree103.star (Classical.choose h)
def rules : DelayThermal105.Rules A (Finset Edge) where
  branches := fun s => if h : live s then (active s h).powerset.erase ∅ else ∅
  child := child
  weight := fun _ H => -(-1:ℝ)^H.card
  wait := fun _ H => H.card-1
  base := fun s => if live s then 0 else 1
  bounded := by intro s; dsimp only; split_ifs <;> norm_num
theorem budget (r : ℝ) (hr : 0≤r) (small : (1+r)^6≤2) : rules.normBudget r := by
  intro s
  by_cases h : live s
  · simp only [rules,dif_pos h]
    have eqn := Finset.sum_congr (s₁:=(active s h).powerset.erase ∅) rfl
      (g:=fun H : Finset Edge => r^H.card) (f:=fun H : Finset Edge => |-(-1:ℝ)^H.card*r^(H.card-1+1)|) (by
        intro H hH
        have p := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hH).1)
        dsimp only
        rw [show H.card-1+1=H.card by omega,abs_mul,abs_neg,abs_pow,abs_pow,abs_of_nonneg hr]
        norm_num)
    rw [eqn,LocalKernel105.cost,active,Degree103.star_card]; linarith
  · simp [rules,h]
theorem terminal (s : A) (h : ¬live s) (K : ℝ) (hk : 0≤K) : C K s=1 := by
  have ev (v : Point) : Even (s.pow v) := (Nat.even_or_odd (s.pow v)).resolve_right (fun hh => h ⟨v,hh⟩)
  have eqn : ∀ᶠ D : Finset Point in atTop,box D s K=1 := by
    filter_upwards [eventually_ge_atTop s.carrier] with D hd
    change s.carrier⊆D at hd
    change box D s K=1
    rw [box,dif_pos hd]
    let f := CoreBox105.retract D ⟨_,hd s.root⟩
    let a := fun e : Edge => f e.1
    let b := fun e : Edge => f (Incident102.tip e)
    have ch (σ : D → Bool) : chi (fun v : D => s.pow v.val) σ=1 := by
      apply Finset.prod_eq_one
      intro v _
      cases σ v <;> simp [Incident102.sign,(ev v.val).neg_one_pow]
    have eqn : gibbs (induced D) a b K (fun v : D => s.pow v.val)=gibbs (induced D) a b K (fun _ => 0) := by
      unfold gibbs; simp_rw [ch]; simp [chi]
    change _ / gibbs (induced D) a b K (fun _ => 0)=1
    rw [eqn,div_self (vacuum _ _ _ _).ne']
  exact tendsto_nhds_unique (limit _ _ hk) (tendsto_const_nhds.congr' (eqn.mono fun _ ht => ht.symm))

theorem rec (s : A) (K : ℝ) (hk : 0≤K) :
    C K s=rules.base s+∑ i∈rules.branches s,rules.weight s i*K.tanh^(rules.wait s i+1)*C K (rules.child s i) := by
  by_cases h : live s
  · simp only [rules,if_pos h,zero_add,dif_pos h]
    rw [InfiniteStar105.update s _ (Classical.choose_spec h) K hk,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro H hH
    have p := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hH).1)
    rw [show H.card-1+1=H.card by omega,show -K.tanh=(-1:ℝ)*K.tanh by ring,mul_pow]
    ring
  · simpa [rules,h] using terminal s h K hk

theorem series (r : ℝ) (hr : 0<r) (small : (1+r)^6≤2) (s : A) (K : ℝ) (hk : 0≤K)
    (inside : |K.tanh/r|<1) : C K s=((rules.unfoldSystem r (budget r hr.le small)).series (s,0)).sum (K.tanh/r) := by
  apply rules.identify r _ (budget r hr.le small) inside _ (fun t => Cbound t K hk)
  intro t
  rw [show r*(K.tanh/r)=K.tanh by field_simp]; exact rec t _ hk
theorem error (r : ℝ) (hr : 0<r) (small : (1+r)^6≤2) (K : ℝ) (hk : 0≤K)
    (inside : |K.tanh/r|≤1) (s : A) (n : ℕ) :
    let g := rules.unfoldSystem r (budget r hr.le small)
    |C K s-∑ j∈Finset.range n,g.a (s,0) j*(K.tanh/r)^j| ≤ |K.tanh/r|^n := by
  let z := K.tanh/r
  let g := rules.unfoldSystem r (budget r hr.le small)
  let f := DelayThermal105.Rules.tilted (C K) z
  have h (t : A) : C K t=rules.base t+∑ i∈rules.branches t,rules.weight t i*(r*z)^(rules.wait t i+1)*C K (rules.child t i) := by
    rw [show r*z=K.tanh by dsimp [z]; field_simp]; exact rec t _ hk
  have step := rules.solves r z (budget r hr.le small) (C K) h
  have bound (sk : A×ℕ) : |f sk|≤1 := by
    rw [show f sk=z^sk.2*C K sk.1 by rfl,abs_mul,abs_pow]
    exact mul_le_one (pow_le_one _ (abs_nonneg _) inside) (abs_nonneg _) (Cbound _ _ hk)
  have eqn := g.trunc z f step n (s,0)
  have rhs : C K s-(∑ j∈Finset.range n,g.a (s,0) j*z^j)=z^n*g.iter f n (s,0) := by
    simpa only [f,DelayThermal105.Rules.tilted,pow_zero,one_mul] using (sub_eq_iff_eq_add.mpr (eqn.trans (add_comm _ _)))
  change |C K s-(∑ j∈Finset.range n,g.a (s,0) j*z^j)|≤|z|^n
  rw [rhs,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (by positivity) (g.iterBound _ bound _ _)
end
end ThermalSeries105
#print axioms ThermalSeries105.series

