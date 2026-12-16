import Tower206

namespace Cubic206
noncomputable section

variable {K R : Type} [Field K] [Field R] [Algebra K R]

theorem Place.mul_cap (P : Place R) {x y : R} (hx : x ∈ P.A) (hy : y ∈ P.A) :
    P.p (x*y) ≤ P.p x + P.p y := by
  by_cases h : x = 0
  · simp [h,P.zero]
  by_cases g : y = 0
  · simp [g,P.zero]
  exact (P.mul hx hy h g).le

namespace Tower
variable (T : Tower K R)

/-- The class of S_d is a coordinate for the last quadratic extension.
    Both coefficients are regular, with explicit *lower-level* pole caps. -/
theorem split (n : ℕ) (x : R) (hx : x ∈ (T.P (n+1)).A)
    (hp : (T.P (n+1)).p x ≤ 8*D (n+1)^3) :
    ∃ a ∈ (T.P n).A, ∃ b ∈ (T.P n).A, x = a + b*T.S (D n) ∧
      (T.P n).p a ≤ 43*D n^3 ∧ (T.P n).p b ≤ 43*D n^3 := by
  let b := x + T.sig n x
  let a := x + b*T.S (D n)
  have lt : D n < D (n+1) := by rw [twice]; have := pos n; omega
  have hS := T.reg _ _ lt
  have hb := (T.P (n+1)).A.add_mem hx (T.sigA n x hx)
  have fb : T.sig n b = b := by simp only [b,map_add,T.invol n x hx,add_comm]
  have b0 : b ∈ (T.P n).A := T.fixed n b hb fb
  have hM : b*T.S (D n) ∈ (T.P (n+1)).A := (T.P (n+1)).A.mul_mem hb hS
  have ha : a ∈ (T.P (n+1)).A := (T.P (n+1)).A.add_mem hx hM
  have fa : T.sig n a = a := by
    dsimp only [a]
    rw [map_add,map_mul,fb,T.shift,mul_add,mul_one]
    calc
      _ = x + b*T.S (D n) + (T.sig n x + T.sig n x) := by dsimp only [b]; ring
      _ = _ := by rw [T.char2,add_zero]
  have a0 := T.fixed n a ha fa
  refine ⟨a,a0,b,b0,?_,?_⟩
  · dsimp only [a]
    rw [add_assoc,T.char2,add_zero]
  have pb : (T.P (n+1)).p b ≤ (T.P (n+1)).p x := by
    apply ((T.P (n+1)).add hx (T.sigA n x hx)).trans
    rw [T.sigP n _ hx,max_self]
  have pS : (T.P (n+1)).p (T.S (D n)) ≤ 22*D n^3 := by
    apply (T.bound _ _ lt).trans
    rw [twice]
    have hd : 1 ≤ D n := pos n
    nlinarith [Nat.mul_le_mul_left (D n ^ 2) hd]
  have pa : (T.P (n+1)).p a ≤ (T.P (n+1)).p x + 22*D n^3 := by
    apply ((T.P (n+1)).add hx hM).trans
    exact max_le (Nat.le_add_right _ _) (((T.P (n+1)).mul_cap hb hS).trans
      (Nat.add_le_add pb pS))
  have pb' := pb
  rw [T.scale n a a0] at pa
  rw [T.scale n b b0] at pb'
  rw [twice] at hp
  constructor <;> nlinarith

/-- The ground ring at level one. Its only leading coefficients are 1. -/
theorem seed (C : Cost R) (f : T.Fits C) :
    ∀ x ∈ (T.P 0).A, (T.P 0).p x ≤ 8 → x ∈ C.W 1875 := by
  suffices aux : ∀ m, ∀ x ∈ (T.P 0).A, (T.P 0).p x = m →
      m ≤ 8 → x ∈ C.W 1875 from fun x h => aux _ x h rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hx hm hm'
    by_cases hx0 : x = 0
    · rw [hx0]; exact C.zero _
    have hy := (T.P 0).A.pow_mem (T.yA 0) m
    have py : (T.P 0).p x = (T.P 0).p (T.y^m) := by
      rw [hm,y,(T.P 0).power (T.yA 0) T.y0,T.yp]
      simp [D]
    have cy : T.y^m ∈ C.W 1875 :=
      C.mono (show m*1 ≤ 1875 by omega) (C.power f.coord m)
    by_cases h : x-T.y^m = 0
    · exact (sub_eq_zero.mp h).symm ▸ cy
    have lt := (T.P 0).drop hx hy hx0 (pow_ne_zero m T.y0) py h
    have hh := ih _ (lt.trans_eq hm) _ ((T.P 0).A.sub_mem hx hy) rfl (by omega)
    simpa only [y,sub_add_cancel] using C.add hh cy

/-- Every regular element in a quadratic normalized-pole window is
    generated at linear weight. This is uniform in the dyadic level. -/
theorem window (C : Cost R) (f : T.Fits C) (n : ℕ) :
    ∀ x ∈ (T.P n).A, (T.P n).p x ≤ 8*D n^3 → x ∈ C.W (1875*D n) := by
  induction n with
  | zero => simpa [D] using T.seed C f
  | succ n ih =>
    intro x hx hp
    obtain ⟨a,ha,b,hb,e,pa,pb⟩ := T.split n x hx hp
    obtain ⟨z,hz,w,hn,hc,hp',hsmall,hslope⟩ := T.cheap C f n
    have lift := (T.P n).fill C (pos n) hz hn hc hp' hsmall hslope (T.realize n) ih
    rw [e,twice]
    exact C.add (C.mono (by omega) (lift _ ha pa))
      (C.mono (by omega) (C.mul (lift _ hb pb) (f.jets _)))

#print axioms Place.mul_cap
#print axioms split
#print axioms seed
#print axioms window
end Tower
end
end Cubic206
