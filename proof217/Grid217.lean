import Kernel202
set_option autoImplicit false
namespace Squeeze217
open Filter
open scoped Topology
noncomputable section

def node (i n : ℕ) : ℝ := (i:ℝ)/n
def test (U L : ℕ→ℝ→ℝ) (n : ℕ) (e : ℝ) : Prop :=
  ∀i<n,U n (node i n) - L n (node (i+1) n) ≤ e

theorem adjacent (i n : ℕ) (h : i<n) :
    node i n ∈ Set.Icc (0:ℝ) 1 ∧ node (i+1) n ∈ Set.Icc (0:ℝ) 1 ∧
      node (i+1) n = node i n+1/(n:ℝ) := by
  have w : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold node
  exact ⟨⟨by positivity,(div_le_one w).mpr (by exact_mod_cast h.le)⟩,
    ⟨by positivity,(div_le_one w).mpr (by exact_mod_cast (show i+1≤n by omega))⟩,
    by rw [Nat.cast_succ,add_div]⟩

theorem marks (n : ℕ) (x : ℝ) (p : 0<n) (l : 0≤x) (h : x≤1) :
    ∃i<n, node i n≤x ∧ x≤node (i+1) n := by
  have w : (0:ℝ)<n := by exact_mod_cast p
  rcases eq_or_lt_of_le h with eq|lt
  · subst x
    refine ⟨n-1,by omega,(adjacent _ _ (show n-1<n by omega)).1.2,?_⟩
    rw [show n-1+1=n by omega,node,div_self w.ne']
  have a : 0≤x*n := by positivity
  refine ⟨⌊x*n⌋₊,(Nat.floor_lt a).mpr (mul_lt_of_lt_one_left w lt),
    (div_le_iff w).mpr (Nat.floor_le a),?_⟩
  rw [node,Nat.cast_succ]
  exact (le_div_iff w).mpr (Nat.lt_floor_add_one _).le

theorem verified (U L : ℕ→ℝ→ℝ) (n : ℕ) (δ x : ℝ) (s : 0<n) (p : 0≤x)
    (q : x≤1) (u : Antitone (U n)) (l : Antitone (L n)) (t : test U L n (δ^2)) :
    U n x-L n x≤δ^2 := by
  obtain ⟨i,h,a,b⟩ := marks _ _ s p q
  exact (sub_le_sub (u a) (l b)).trans (t i h)

theorem testGap (m y Z ε : ℝ) (h : 0≤Z) (p : Z≤m) (q : m≤y) (w : 0≤ε)
    (e : y^2-Z^2≤ε^2) : 0≤y-m ∧ y-m≤ε ∧ m-Z≤ε := by
  have i : (y-Z)^2≤ε^2 := by nlinarith [mul_nonneg h (sub_nonneg.mpr (p.trans q))]
  have g : y-Z≤ε := by nlinarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem gridLimit (U L : ℕ→ℝ→ℝ) (u : ∀n,Continuous (U n)) (l : ∀n,Continuous (L n))
    (p : ∀x∈Set.Icc (0:ℝ) 1, Antitone (fun n => U n x) ∧ Monotone (fun n => L n x))
    (d : ∀x∈Set.Icc (0:ℝ) 1,∀ε:ℝ,0<ε → ∃n,U n x-L n x<ε)
    (ε:ℝ) (e : 0<ε) : ∀ᶠ n in atTop, test U L n ε := by
  by_contra bad
  obtain ⟨n,w,g⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  have counter (j : ℕ) : ∃i<n j, ε < U (n j) (node i (n j)) -
      L (n j) (node (i+1) (n j)) := by
    have t := g j
    unfold test at t
    push_neg at t
    exact t
  choose i hi h using counter
  let a (j : ℕ) := node (i j) (n j)
  let b (j : ℕ) := node (i j+1) (n j)
  have av (j : ℕ) : a j∈Set.Icc (0:ℝ) 1 := (adjacent _ _ (hi j)).1
  have bv (j : ℕ) : b j∈Set.Icc (0:ℝ) 1 := (adjacent _ _ (hi j)).2.1
  obtain ⟨x,hx,φ,f,t⟩ := isCompact_Icc.tendsto_subseq av
  have w' := w.comp f.tendsto_atTop
  have m : Tendsto (fun j => (1:ℝ)/(n (φ j):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp w')
  have y : Tendsto (b ∘ φ) atTop (𝓝 x) := by
    have c := t.add m
    rw [add_zero] at c
    have r : (b ∘ φ)=(fun j => (a ∘ φ) j+1/(n (φ j):ℝ)) :=
      funext (fun j => (adjacent _ _ (hi (φ j))).2.2)
    rw [r]
    exact c
  obtain ⟨k,s⟩ := d _ hx _ e
  have r := ((u k).tendsto _ |>.comp t).sub ((l k).tendsto _ |>.comp y)
  have q := r.eventually (gt_mem_nhds s)
  obtain ⟨j,hj,tj⟩ := (q.and (w'.eventually (eventually_ge_atTop k))).exists
  have e1 : U (n (φ j)) (a (φ j)) ≤ U k (a (φ j)) := (p _ (av _)).1 tj
  have e2 : L k (b (φ j)) ≤ L (n (φ j)) (b (φ j)) := (p _ (bv _)).2 tj
  exact (not_lt_of_ge (sub_le_sub e1 e2)) ((show U k (a (φ j))-L k (b (φ j))<ε from hj).trans
    (h (φ j)))

#print axioms adjacent
#print axioms marks
#print axioms verified
#print axioms testGap
#print axioms gridLimit
end
end Squeeze217
