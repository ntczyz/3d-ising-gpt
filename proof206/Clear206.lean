import Link206
import Grid206

namespace Cubic206
noncomputable section
variable {K R : Type} [Field K] [Field R] [Algebra K R]

/-- Clearing one denominator per unit of weight, possibly after Frobenius. -/
def Cost.pull (C : Cost R) (φ : R →+* R) {a : R} {k : ℕ} (ha : a ∈ C.W k) :
    Cost R where
  W n := {x | a^n * φ x ∈ C.W (n*k)}
  mono := by
    intro i j le x hx
    change a^i * φ x ∈ C.W (i*k) at hx
    change a^j * φ x ∈ C.W (j*k)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add,Nat.add_mul,mul_right_comm]
    exact C.mul hx (C.power ha b)
  zero := by
    intro n
    change a^n * φ 0 ∈ C.W (n*k)
    rw [map_zero,mul_zero]
    exact C.zero _
  one := by
    change a^0 * φ 1 ∈ C.W (0*k)
    simpa using C.one
  add := by
    intro i x y hx hy
    change a^i * φ (x+y) ∈ C.W (i*k)
    rw [map_add,mul_add]
    exact C.add hx hy
  mul := by
    intro i j x y hx hy
    change a^(i+j) * φ (x*y) ∈ C.W ((i+j)*k)
    rw [pow_add,map_mul,mul_mul_mul_comm,Nat.add_mul]
    exact C.mul hx hy

def Place.band (P : Place R) (cut rate : ℕ) : Cost R where
  W i := {x | i < cut → x ∈ P.A ∧ P.p x ≤ rate*i}
  mono := by
    intro i j le x hx hj
    obtain ⟨h,g⟩ := hx (lt_of_le_of_lt le hj)
    exact ⟨h,g.trans (Nat.mul_le_mul_left _ le)⟩
  zero := by
    intro i _
    exact ⟨P.A.zero_mem,by rw [P.zero]; exact Nat.zero_le _⟩
  one := by
    intro _
    exact ⟨P.A.one_mem,by rw [P.one]; omega⟩
  add := by
    intro i x y hx hy hi
    obtain ⟨a,b⟩ := hx hi
    obtain ⟨c,d⟩ := hy hi
    exact ⟨P.A.add_mem a c,(P.add a c).trans (max_le b d)⟩
  mul := by
    intro i j x y hx hy h
    obtain ⟨a,b⟩ := hx (by omega)
    obtain ⟨c,d⟩ := hy (by omega)
    rw [Nat.mul_add]
    exact ⟨P.A.mul_mem a c,(P.mul_cap a c).trans (Nat.add_le_add b d)⟩

def fourth (two : ∀ x : R, x+x=0) : R →+* R where
  toFun := fun x => x^4
  map_zero' := by simp
  map_one' := by simp
  map_mul' := fun x y => mul_pow x y 4
  map_add' := four_add two

namespace Link
variable {T : Tower K R} (L : Link T)

def G := words L.z L.g

theorem plus : 1+L.z ∈ L.G.W 1 :=
  L.G.add (L.G.mono (by decide : 0 ≤ 1) L.G.one) (words_coord L.z L.g)

theorem clear_base : (1+L.z)^4 ∈ L.G.W 12 :=
  L.G.mono (by decide : 4*1 ≤ 12) (L.G.power L.plus 4)

def back : Cost R := L.G.pull (fourth T.char2) L.clear_base

theorem back_fits : T.Fits L.back := by
  apply L.forward
  · change ((1+L.z)^4)^1 * T.y^4 ∈ L.G.W (1*12)
    rw [pow_one,←mul_pow,mul_comm (1+L.z),L.reverse]
    exact L.G.mono (by decide : 4*1 ≤ 1*12) (L.G.power (words_coord L.z L.g) 4)
  intro i
  change ((1+L.z)^4)^i * (L.z^i*L.B i)^4 ∈ L.G.W (i*12)
  rw [←pow_mul,mul_pow,←pow_mul,mul_comm i 4,←L.frob]
  have h1 := L.G.power L.plus (4*i)
  have h2 := L.G.power (words_coord L.z L.g) (4*i)
  have h3 := words_g L.z L.g (4*i)
  exact L.G.mono (by omega : (4*i)*1+((4*i)*1+4*i) ≤ i*12)
    (L.G.mul h1 (L.G.mul h2 h3))

theorem physical_grid (n : ℕ) (i : Tower.Grid n) :
    ((1+L.z)^4)^(1875*D n) * (T.vertex n i)^4 ∈ L.G.W (22500*D n) := by
  have h := T.grid_mem L.back L.back_fits n i
  change ((1+L.z)^4)^(1875*D n) * (T.vertex n i)^4 ∈ L.G.W ((1875*D n)*12) at h
  rwa [show 22500*D n = (1875*D n)*12 by ring]

theorem lower {F : Type} [Field F] [Algebra F K] [Algebra F R] [IsScalarTower F K R]
    (bin : ∀ c : F, c=0 ∨ c=1)
    (ht : LinearIndependent F (fun j : ℕ => T.t^j)) (n : ℕ) :
    ∃ v : Tower.Grid n → R, LinearIndependent F v ∧ ∀ i, v i ∈ L.G.W (22500*D n) :=
  ⟨_,frob_independent (T.grid_free ht n) T.char2 bin
    (pow_ne_zero (1875*D n) (pow_ne_zero 4 L.nz')),L.physical_grid n⟩

#print axioms back_fits
#print axioms physical_grid
#print axioms lower
end Link
end
end Cubic206
