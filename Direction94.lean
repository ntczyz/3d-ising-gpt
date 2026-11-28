import Fisher94

namespace Direction94

def fourth {R : Type*} [CommRing R] (a b c : R) := a*b+a*c+b*c
def shells {R : Type*} [CommRing R] (a b c : R) := a^3+b^3+c^3
def sixth {R : Type*} [CommRing R] (m a b c : R) :=
  -(m-1)*shells a b c + (a^2*b+a^2*c+b^2*a+b^2*c+c^2*a+c^2*b)-36*a*b*c

theorem polar_cancel (m a : ℂ) :
    fourth a (-a) 0 = -a^2 ∧ sixth m a (-a) 0=0 := by
  unfold fourth sixth shells
  constructor <;> ring

theorem no_flat_ray (m a b c : ℂ) (h4 : fourth a b c=0)
    (h : sixth m a b c=0) (hn : sixth (m+1) a b c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have hp : shells a b c=0 := by
    unfold sixth at h hn
    linear_combination h-hn
  unfold fourth at h4
  unfold sixth at h
  rw [hp] at h
  have prod0 : a*b*c=0 := by
    linear_combination ((a+b+c)*h4-h)/39
  have sum0 : (a+b+c)^3=0 := by
    unfold shells at hp
    linear_combination hp+3*(a+b+c)*h4-3*prod0
  have s := pow_eq_zero sum0
  rcases mul_eq_zero.mp prod0 with ab|hc
  · rcases mul_eq_zero.mp ab with ha|hb
    · subst a
      simp_all [mul_eq_zero] <;> aesop
    · subst b
      simp_all [mul_eq_zero] <;> aesop
  · subst c
    simp_all [mul_eq_zero] <;> aesop

end Direction94
