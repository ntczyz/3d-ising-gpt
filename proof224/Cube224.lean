import Square224
import Power224
import Corner224
set_option autoImplicit false
namespace Release224
open Finset Squeeze217
noncomputable section
variable {X : Type} [AddCommGroup X]

def axis (a : X) (i : ℕ×ℕ) := i.1 • a-i.2 • a
def delta (a b c : X) (i j k:ℕ×ℕ) := axis a i+axis b j+axis c k
def cube (a b c : X) (G : X→ℝ) (n : ℕ) :=
  (∑i∈square n,∑j∈square n,∑k∈square n,G (delta a b c i j k))/(n:ℝ)^6
def symmetry (a b c : X) (f : X→ℝ) :=
  f b=f a ∧ f c=f a ∧
  (∀i j,f (axis a i + axis b j)=f (axis a i - axis b j)) ∧
  (∀i j k,f (axis a i + axis b j + axis c k)=f (axis a i + axis b j - axis c k))

theorem mirrored {D : ℝ} {f : X→ℝ} {a b c : X} (i j k:ℕ×ℕ)
    (p : Stationary f D) (s : symmetry a b c f) :
    f (delta a b c i j k)≤(lineD i^2+lineD j^2+lineD k^2)*f a := by
  apply (cross _ _ _ p (s.2.2.1 i j) (s.2.2.2 i j k)).trans
  have A := axisDiff a i.1 i.2 p
  have B := axisDiff b j.1 j.2 p
  have C := axisDiff c k.1 k.2 p
  rw [s.1] at B
  rw [s.2.1] at C
  simp only [axis,lineD,sq_abs,add_mul]
  exact add_le_add (add_le_add A B) C

theorem reduced {D : ℝ} (F G : X→ℝ) (a b c : X) (n : ℕ) (j : 0<n)
    (u : Stationary (fun x=>G x-F x) D) (r : symmetry a b c (fun x=>G x-F x)) :
    cube a b c G n-cube a b c F n ≤ ((n:ℝ)^2-1)*(G a-F a)/2 := by
  have e := cubeAverage n (fun i j k=>G (delta a b c i j k)-F (delta a b c i j k))
    (G a-F a) (fun i j k=>mirrored i j k u r)
  simp only [sum_sub_distrib] at e
  rw [cube,cube,←sub_div,div_le_div_iff (by positivity) (by positivity)]
  linarith only [e]

theorem transfer {D : ℝ} (F G : X→ℝ) (m M : ℝ) (a b c : X)
    (p : Stationary (fun x=>G x-F x) D) (s : symmetry a b c (fun x=>G x-F x))
    (t : M^2≤1) (e : ∀n,0<n→cube a b c F n-m^2≤6/n)
    (g : ∀n,0<n→M^2≤cube a b c G n) :
    2*(M^2-m^2)^3≤243*(G a-F a) := by
  apply power _ _ (by linarith [sq_nonneg m]) (nonneg p a)
  intro n j
  linarith only [reduced F G a b c n j p s,e n j,g n j]

theorem momentPower (m M d : ℝ) (q : 0≤m) (g : m≤M)
    (u : 2*(M^2-m^2)^3≤243*d) : 2*(M-m)^6≤243*d := by
  have h : (M-m)^2≤M^2-m^2 := by linarith [mul_nonneg q (sub_nonneg.mpr g)]
  have w := pow_le_pow_left (sq_nonneg (M-m)) h 3
  linarith only [w,u]

#print axioms mirrored
#print axioms reduced
#print axioms transfer
#print axioms momentPower
end
end Release224
