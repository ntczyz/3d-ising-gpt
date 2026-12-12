import Words155Strip
open Finset Mirror150 Bridge155
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {D : X → ℝ} {V : Sq X} {n : ℕ}
local notation "L" => Line X

structure Valid (D : X → ℝ) (V : Sq X) : Prop where
  d : ∀ i,0<D i
  v : ∀ i j,0<V i j
  inj : inject V
  dual : ∀ i,∃ f : X → ℝ,∀ j, (∑ k,f k * V k j) = if i=j then 1 else 0

theorem touch_inj (ok : Valid D V) (n : ℕ) : ∀ i,inject (touch D V n i) := by
  induction n with
  | zero =>
    intro i v e
    funext x
    rw [Subsingleton.elim x default]
    simpa [back_apply,touch,Bridge155.row] using congrFun e x
  | succ n ih =>
    intro i v e
    have a (j : X) : (fun x => ∑ k,V k j * v (Fin.cons k x)) = (0 : L n → ℝ) := by
      apply ih j
      funext y
      have p := congrFun e (Fin.cons j y)
      rw [touch_back,Fin.cons_zero,strip_back,Pi.zero_apply] at p
      exact (mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (ok.v i j).ne')).resolve_left
        (ok.d j).ne'
    have f (x : L n) : (fun i => v (Fin.cons i x)) = 0 := by
      apply ok.inj
      exact funext (fun j => congrFun (a j) x)
    funext x
    simpa using congrFun (f (Fin.tail x)) (x 0)

theorem strip_inj [Nonempty X] (ok : Valid D V) (n : ℕ) :
    inject (strip D V (n+1)) := by
  intro v e
  let i := Classical.arbitrary X
  apply touch_inj ok (n+1) i
  funext x
  rw [touch_back,e,Pi.zero_apply,mul_zero]

def coord (D : X → ℝ) (V : Sq X) (n : ℕ)
    (N : Submodule ℝ (L (n+1) → ℝ)) : Prop :=
  ∀ v,v∈N → ∀ i,slice i (back (strip D V (n+1)) v) ∈ N

def fixed (D : X → ℝ) (V : Sq X) (n : ℕ)
    (N : Submodule ℝ (L n → ℝ)) : Prop :=
  ∀ v,v∈N → ∀ i,back (touch D V n i) v ∈ N

theorem coords (ok : Valid D V) {N : Submodule ℝ (L (n+1) → ℝ)}
    (p : fixed D V (n+1) N) : coord D V n N := by
  intro v hv i
  obtain ⟨f,h⟩ := ok.dual i
  have e : slice i (back (strip D V (n+1)) v) =
      ∑ j,f j • back (touch D V (n+1) j) v := by
    funext x
    simp only [slice_at,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,touch_back,
      ←mul_assoc,←sum_mul,h,ite_mul,one_mul,zero_mul]
  rw [e]
  exact N.sum_mem (fun j _ => N.smul_mem _ (p v hv j))

def fiber (N : Submodule ℝ (L (n+1) → ℝ)) (i : X) := N.comap (pick i n)

theorem spread (ok : Valid D V) {N : Submodule ℝ (L (n+1) → ℝ)}
    (p : coord D V n N) {j : X} {v : L n → ℝ} (hv : v∈fiber N j) (i : X) :
    back (touch D V n i) v ∈ fiber N i := by
  have a := p _ hv i
  rw [slice_pick] at a
  have h := N.smul_mem (D i * V j i)⁻¹ a
  rw [inv_smul_smul₀ (mul_pos (ok.d i) (ok.v j i)).ne'] at h
  exact h

theorem invariant_preimage {Y : Type*} [Fintype Y] {M : Sq Y}
    (p : inject M) {N : Submodule ℝ (Y → ℝ)}
    (stable : ∀ v,v∈N → back M v∈N)
    {x : Y → ℝ} (hx : back M x∈N) : x∈N := by
  have u : Function.Injective (back M) := by
    intro a b e
    exact sub_eq_zero.mp (p _ (by rw [map_sub,e,sub_self]))
  let A : N →ₗ[ℝ] N := (back M).restrict stable
  have f : Function.Injective A := by
    intro a b e
    exact Subtype.ext (u (congrArg Subtype.val e))
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp f) (⟨back M x,hx⟩ : N)
  have q : z.val=x := u (congrArg Subtype.val hz)
  exact q ▸ z.property

theorem same (ok : Valid D V) {N : Submodule ℝ (L (n+1) → ℝ)}
    (p : coord D V n N) {j : X} {v : L n → ℝ} (hv : v∈fiber N j) (i : X) :
    v∈fiber N i :=
  invariant_preimage (touch_inj ok n i) (fun _ h => spread ok p h i) (spread ok p hv i)

theorem thinner (ok : Valid D V) {N : Submodule ℝ (L (n+1) → ℝ)}
    (p : coord D V n N) (i : X) : fixed D V n (fiber N i) :=
  fun _ hv j => same ok p (spread ok p hv j) i


def Avoids {Y : Type*} (N : Submodule ℝ (Y → ℝ)) :=
  ∀ v,v∈N → (∀ y,0≤v y) → v=0

theorem avoid_fiber {N : Submodule ℝ (L (n+1) → ℝ)}
    (p : Avoids N) (i : X) : Avoids (fiber N i) := by
  intro v hv nv
  have a : ∀ y, 0≤pick i n v y := by
    intro y
    simp only [pick,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · exact nv _
    · exact le_rfl
  have z := p _ hv a
  funext y
  simpa only [pick_cons,ite_true,Pi.zero_apply] using congrFun z (Fin.cons i y)

theorem remove_layer [Nonempty X] (ok : Valid D V)
    {N : Submodule ℝ (L (n+1) → ℝ)} (p : coord D V n N)
    (h : ∀ i,∀ v,v∈fiber N i → v=0) :
    ∀ v,v∈N → v=0 := by
  intro v hv
  apply strip_inj ok n
  funext y
  have a := h (y 0) _ (p v hv (y 0))
  simpa only [restrict,Fin.cons_self_tail,Pi.zero_apply] using congrFun a (Fin.tail y)

theorem no_fixed [Nonempty X] (ok : Valid D V) {N : Submodule ℝ (L n → ℝ)}
    (p : fixed D V n N) (a : Avoids N) :
    ∀ v,v∈N → v=0 := by
  induction n with
  | zero =>
    intro v hv
    by_cases b : 0≤v default
    · exact a v hv (fun i => by rw [Subsingleton.elim i default]; exact b)
    · exact neg_eq_zero.mp (a (-v) (N.neg_mem hv) (fun i => by
        rw [Subsingleton.elim i default,Pi.neg_apply]
        exact neg_nonneg.mpr (le_of_not_ge b)))
  | succ n ih =>
    have k := coords ok p
    exact remove_layer ok k (fun i => ih (thinner ok k i) (avoid_fiber a i))

theorem no_coord [Nonempty X] (ok : Valid D V) {N : Submodule ℝ (L (n+1) → ℝ)}
    (p : coord D V n N) (a : Avoids N) :
    ∀ v,v∈N → v=0 :=
  remove_layer ok p (fun i => no_fixed ok (thinner ok p i) (avoid_fiber a i))

#print axioms no_fixed
#print axioms no_coord
#print axioms touch_inj
#print axioms strip_inj
#print axioms coords
#print axioms invariant_preimage
#print axioms same
#print axioms thinner
end Words155

