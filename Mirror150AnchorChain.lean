import Mirror150AnchorFold
import ReturnSpectral150
open scoped BigOperators Matrix
open Finset Pauli149 Tile148 Return150 IsingPair150
noncomputable section
namespace Mirror150.Anchor
variable {I : Type*} [Fintype I] [DecidableEq I]

def orderOK (E : Finset (I × I)) (d : ℕ) : Finset I → List I → Prop
  | _, [] => True
  | J, i::l => degree E i + 2 ≤ d + 2 * pinned E i J ∧ orderOK E d (insert i J) l

def guard (E : Finset (I × I)) (d : ℕ) (i : I) (x : Config I) :=
  degree E i + 2 ≤ d + 2 * mismatches E i x

theorem pass {E : Finset (I × I)} {d : ℕ} {h : Config I → ℝ} {L c : ℝ}
    (n : ℕ) (hl : 1≤L) (enough : 1 ≤ (1-(Return150.delta c)^n)*L)
    (hv : ∀ x, 0≤h x)
    (l : List I) (nd : l.Nodup) (J : Finset I) (hd : orderOK E d J l)
    {A : Mat I} (nn : Positive A)
    (bias : ∀ i ∈ l, Bias A (changeAt i) (guard E d i) c)
    (hb : ∀ i ∈ l, ∀ y, guard E d i y → h y ≤ c * h (changeAt i y))
    {s : Config I → Bool} (fixed : ∀ x, s x=true → ∀ j ∈ J, x j=false)
    (supp : Supported A s) (big : Minor A s h L) :
    Minor (process (n+1) A l) (passed s l) h L := by
  induction l generalizing A s J with
  | nil => exact big
  | cons i l ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨u,v⟩ := hd
    have b := bias i (by simp)
    have g (x : Config I) (hs : s x=true) (hp : pin i x=false) : guard E d i x := by
      have y : x i=true := by simpa [pin] using hp
      have z := forced E i J x y (fixed x hs)
      unfold guard
      omega
    have hit := b.hit nn (change_twice i) supp (pin_self i) g hv (hb i (by simp))
    have low := lower nn supp hv big hl hit (range_delta c).1 (range_delta c).2.le n enough
    have next (j : I) (hj : j ∈ l) :
        Bias (Return150.cut A (pin i) (n+1)) (changeAt j) (guard E d j) c := by
      have ne : j ≠ i := fun e => notin (e ▸ hj)
      exact (bias j (List.mem_cons_of_mem _ hj)).reduce nn (pin_other ne) _
    refine ih rest _ v (positive_cut nn _ _) next
      (fun j hj => hb j (List.mem_cons_of_mem _ hj)) ?_ (supported_cut supp _ _) low
    intro x hx j hj
    obtain ⟨a,e⟩ := (Bool.and_eq_true _ _).mp hx
    rcases mem_insert.mp hj with z | z
    · subst j
      simpa [pin] using e
    exact fixed x a j z

theorem read {A : Mat I} {a : I} (supp : Supported A (pin a))
    (n : ℕ) (l : List I) (all : ∀ i, i=a ∨ i ∈ l) (h : Config I → ℝ) :
    (process n A l *ᵥ h) plus = process n A l plus plus * h plus := by
  have hs := supported_process n supp l
  unfold Matrix.mulVec Matrix.dotProduct
  rw [sum_eq_single (plus (I:=I))]
  · intro y _ ne
    have bad : passed (pin a) l y=false := by
      cases e : passed (pin a) l y with
      | false => rfl
      | true =>
        obtain ⟨u,v⟩ := (passed_iff ..).mp e
        exfalso
        apply ne
        funext i
        rcases all i with hi|hi
        · subst i; simpa [pin,plus] using u
        exact v i hi
    exact mul_eq_zero_of_left (hs _ _ bad) _
  · simp

variable {t q α : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}

theorem scale_pos (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (E : Finset (I × I)) (a : I) {z : ℝ} (hz : 0≤z) :
    Positive (z • anchor (T t q E) a) :=
  fun x y => mul_nonneg hz (anchor_pos (fun x y => (entry_pos t q ht lt hq E x y).le) a x y)

theorem scale_supp (M : Mat I) (a : I) (z : ℝ) :
    Supported (z • anchor M a) (pin a) := by
  intro i j e
  rw [Matrix.smul_apply,anchor_supp M a i j e,smul_zero]

theorem scaled (M : Mat I) (z : ℝ) (v : Config I → ℝ) (x : Config I) :
    ((z • M) *ᵥ v) x=z * (M *ᵥ v) x := by
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]

theorem low (eig : PositivePair t q E α h) (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (n : ℕ) (a : I) (l : List I) (all : ∀ i, i=a ∨ i ∈ l) :
    test n l (anchor (T t q E) a) α⁻¹ ≤ 1 := by
  have u : Major (α⁻¹ • anchor (T t q E) a) h := by
    intro x
    rw [scaled,anchor_eigen eig ht lt hq]
    split
    · rw [←mul_assoc,inv_mul_cancel eig.root.ne',one_mul]
    · rw [mul_zero]; exact (eig.positive x).le
  have v := pass_major n (scale_pos t q ht lt hq E a (inv_pos.mpr eig.root).le)
    (fun i => (eig.positive i).le) u l plus
  rw [read (scale_supp _ _ _) n _ all h] at v
  exact le_of_mul_le_mul_right (v.trans_eq (one_mul _).symm) (eig.positive plus)

theorem high (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (d n : ℕ) (a : I) (l : List I) (all : ∀ i, i=a ∨ i ∈ l)
    (nd : (a::l).Nodup) (hd : orderOK E d {a} l)
    (L : ℝ) (hl : 1≤L) (len : 1 ≤ (1-(Return150.delta (q^d))^n)*L) :
    L ≤ test (n+1) l (anchor (T t q E) a) (L/α) := by
  let A := (L/α) • anchor (T t q E) a
  have hv : ∀ x, 0≤h x := fun i => (eig.positive i).le
  have hz : 0 ≤ L/α := div_nonneg (zero_le_one.trans hl) eig.root.le
  obtain ⟨na,rest⟩ := List.nodup_cons.mp nd
  have src (i : I) : Bias (T t q E) (changeAt i) (guard E d i) (q^d) :=
    fun x y hy => favorable t q ht lt hq hc E i x y hy
  have bias : ∀ i ∈ l, Bias A (changeAt i) (guard E d i) (q^d) :=
    fun i hi => (anchor_bias (a:=a) (src i) (fun e => na (e ▸ hi))).scale hz
  have he : T t q E *ᵥ h=α • h := funext eig.eigen
  have hb : ∀ i ∈ l, ∀ y, guard E d i y → h y ≤ q^d * h (changeAt i y) :=
    fun i _ => (src i).eigen (symmetric t q E) hv eig.root he
  have fixed (x : Config I) (e : pin a x=true) : ∀ j ∈ ({a} : Finset I), x j=false := by
    simpa [pin] using e
  have big : Minor A (pin a) h L := by
    intro x hx
    dsimp only [A]
    rw [scaled,anchor_eigen eig ht lt hq,
      if_pos hx,←mul_assoc,div_mul_cancel₀ _ eig.root.ne']
  have r := pass n hl len hv l rest _ hd (scale_pos t q ht lt hq E a hz)
    bias hb fixed (scale_supp _ _ _) big plus
    ((passed_iff ..).mpr ⟨rfl,fun _ _ => rfl⟩)
  rw [read (scale_supp _ _ _) _ _ all h] at r
  exact le_of_mul_le_mul_right r (eig.positive plus)

#print axioms pass
#print axioms low
#print axioms high
end Mirror150.Anchor
