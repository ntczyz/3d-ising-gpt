import Words155Cone

/-! Reflection equations. Their positive fixed points are strictly definite
once they are known to be positive semidefinite. -/
open Finset Mirror150 Bridge155
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {D : X → ℝ} {V G : Sq X} {n : ℕ} {α : ℝ}
local notation "L" => Line X

def dressed (D : X → ℝ) (V G : Sq X) (n : ℕ) (i : X) : Sq (L (n+1)) :=
  fun x y => G i (y 0) * strip D V (n+1) x y

def evenMap (D : X → ℝ) (V G : Sq X) (n : ℕ) (H : Sq (L (n+1))) :=
  ∑ i,(1:ℝ) • congrue (dressed D V G n i) H

def oddMap (D : X → ℝ) (V : Sq X) (n : ℕ) (F : X → Sq (L n)) (c : X) :=
  ∑ i,(D i * V c i) • congrue (touch D V n i) (F i)

theorem dressed_back (v : L (n+1) → ℝ) (i : X) (a : L (n+1)) :
    back (dressed D V G n i) v a = G i (a 0)*back (strip D V (n+1)) v a := by
  simp only [back_apply,dressed,mul_sum,mul_assoc]

theorem evenMap_psd {H : Sq (L (n+1))} (p : PSD H) :
    PSD (evenMap D V G n H) :=
  PSD.sum _ (fun _ => (p.congr _).scale zero_le_one)

theorem oddMap_psd (ok : Valid D V) {F : X → Sq (L n)} (p : ∀ i, PSD (F i)) (c : X) :
    PSD (oddMap D V n F c) :=
  PSD.sum _ (fun i => ((p i).congr _).scale (mul_pos (ok.d i) (ok.v c i)).le)

theorem even_strict [Nonempty X] (ok : Valid D V)
    (dualG : ∀ i,∃ f : X → ℝ,∀ j, (∑ k,f k * G k j) = if i=j then 1 else 0)
    {H : Sq (L (n+1))} (p : PSD H) (hp : ∀ i j,0<H i j)
    (e : evenMap D V G n H=α • H) : SPD H := by
  have stable : coord D V n (nullSpace H) := by
    intro v hv i
    have z : form (evenMap D V G n H) v=0 := by
      rw [e,form_scale,(form_iff p).mp hv,mul_zero]
    have k := sum_null (F:=fun _ : X => H) (B:=dressed D V G n)
      (c:=fun _ => 1) (fun _ => p) (fun _ => one_pos) z
    obtain ⟨f,h⟩ := dualG i
    have a : slice i (back (strip D V (n+1)) v) =
        ∑ j,f j • back (dressed D V G n j) v := by
      funext x
      simp only [slice_at,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dressed_back,
        ←mul_assoc,←sum_mul,h,ite_mul,one_mul,zero_mul]
    rw [a]
    exact (nullSpace H).sum_mem (fun j _ => (nullSpace H).smul_mem _ (k j))
  exact p.strict (fun v h => no_coord ok stable (positive_avoids hp) v (null_iff.mpr h))

theorem odd_strict [Nonempty X] (ok : Valid D V) (ap : 0<α)
    {F : X → Sq (L n)} (p : ∀ c, PSD (F c)) (hp : ∀ c i j,0<F c i j)
    (e : ∀ c,oddMap D V n F c=α • F c) (c : X) : SPD (F c) := by
  have all (a : X) (v : L n → ℝ) (hv : v∈nullSpace (F a)) (i : X) :
      back (touch D V n i) v ∈ nullSpace (F i) := by
    have z : form (oddMap D V n F a) v=0 := by
      rw [e,form_scale,(form_iff (p a)).mp hv,mul_zero]
    exact sum_null (F:=F) (B:=touch D V n)
      (c:=fun j => D j*V a j) p (fun j => mul_pos (ok.d j) (ok.v a j)) z i
  have stable : fixed D V n (nullSpace (F c)) := by
    intro v hv i
    rw [form_iff (p c)]
    apply (mul_eq_zero.mp ?_).resolve_left ap.ne'
    rw [←form_scale,←e,oddMap,form_sum]
    apply sum_eq_zero
    intro j _
    rw [form_scale,form_back,(form_iff (p j)).mp (all i _ (all c _ hv i) j),mul_zero]
  exact (p c).strict (fun v h => no_fixed ok stable (positive_avoids (hp c)) v
    (null_iff.mpr h))

#print axioms even_strict
#print axioms odd_strict
end Words155
