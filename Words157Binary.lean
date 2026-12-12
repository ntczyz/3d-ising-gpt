import Words157Root
noncomputable section
namespace Words157

/-- Represent the four reciprocal pairs by the even sign patterns on three bits.
Permuting the four input pairs is harmless by the zero-sum characterization below. -/
def Binary (a b c d : ℝ) : Prop :=
  ∃ x y z : ℝ,(x+y+z=a ∨ x+y+z= -a) ∧ (x-y-z=b ∨ x-y-z= -b) ∧
    (-x+y-z=c ∨ -x+y-z= -c) ∧ (-x-y+z=d ∨ -x-y+z= -d)

def Signed (a b c d : ℝ) : Prop :=
  ∃ i j k l : ℝ,(i=a ∨ i= -a) ∧ (j=b ∨ j= -b) ∧ (k=c ∨ k= -c) ∧
    (l=d ∨ l= -d) ∧ i+j+k+l=0

theorem binary_iff (a b c d : ℝ) : Binary a b c d ↔ Signed a b c d := by
  constructor
  · rintro ⟨x,y,z,i,j,k,l⟩
    exact ⟨_,_,_,_,i,j,k,l,by ring⟩
  · rintro ⟨i,j,k,l,hi,hj,hk,hl,z⟩
    refine ⟨(i+j)/2,(i+k)/2,(i+l)/2,?_⟩
    rw [show (i+j)/2+(i+k)/2+(i+l)/2=i by linarith,
      show (i+j)/2-(i+k)/2-(i+l)/2=j by linarith,
      show -((i+j)/2)+(i+k)/2-(i+l)/2=k by linarith,
      show -((i+j)/2)-(i+k)/2+(i+l)/2=l by linarith]
    exact ⟨hi,hj,hk,hl⟩

theorem one_bit {a b c d Q : ℝ} (p : 0<Q) (t : a+b+c+d=4*Q)
    (nb : a+b≠2*Q) (nc : a+c≠2*Q) (nd : a+d≠2*Q) :
    Binary a b c d ↔ a=2*Q ∨ b=2*Q ∨ c=2*Q ∨ d=2*Q := by
  rw [binary_iff]
  constructor
  · rintro ⟨i,j,k,l,(rfl|rfl),(rfl|rfl),(rfl|rfl),(rfl|rfl),e⟩
    · linarith only [t,p,e]
    · exact Or.inr (Or.inr (Or.inr (by linarith only [t,e])))
    · exact Or.inr (Or.inr (Or.inl (by linarith only [t,e])))
    · exact (nb (by linarith only [t,e])).elim
    · exact Or.inr (Or.inl (by linarith only [t,e]))
    · exact (nc (by linarith only [t,e])).elim
    · exact (nd (by linarith only [t,e])).elim
    · exact Or.inl (by linarith only [t,e])
    · exact Or.inl (by linarith only [t,e])
    · exact (nd (by linarith only [t,e])).elim
    · exact (nc (by linarith only [t,e])).elim
    · exact Or.inr (Or.inl (by linarith only [t,e]))
    · exact (nb (by linarith only [t,e])).elim
    · exact Or.inr (Or.inr (Or.inl (by linarith only [t,e])))
    · exact Or.inr (Or.inr (Or.inr (by linarith only [t,e])))
    · linarith only [t,p,e]
  · rintro (e|e|e|e)
    · exact ⟨-a,b,c,d,Or.inr rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl,by linarith⟩
    · exact ⟨a,-b,c,d,Or.inl rfl,Or.inr rfl,Or.inl rfl,Or.inl rfl,by linarith⟩
    · exact ⟨a,b,-c,d,Or.inl rfl,Or.inl rfl,Or.inr rfl,Or.inl rfl,by linarith⟩
    · exact ⟨a,b,c,-d,Or.inl rfl,Or.inl rfl,Or.inl rfl,Or.inr rfl,by linarith⟩

open Real

theorem pattern {a b c d Q : ℝ} (p : 0<Q) (t : a+b+c+d=4*Q)
    (gap : exp (a-Q)+exp (b-Q)+exp (c-Q)+exp (d-Q) ≠
      exp (Q-a)+exp (Q-b)+exp (Q-c)+exp (Q-d)) :
    Binary a b c d ↔ a=2*Q ∨ b=2*Q ∨ c=2*Q ∨ d=2*Q := by
  apply one_bit p t
  · intro e
    apply gap
    rw [show a-Q=Q-b by linarith,show b-Q=Q-a by linarith,
        show c-Q=Q-d by linarith,show d-Q=Q-c by linarith]
    ring
  · intro e
    apply gap
    rw [show a-Q=Q-c by linarith,show b-Q=Q-d by linarith,
        show c-Q=Q-a by linarith,show d-Q=Q-b by linarith]
    ring
  · intro e
    apply gap
    rw [show a-Q=Q-d by linarith,show b-Q=Q-c by linarith,
        show c-Q=Q-b by linarith,show d-Q=Q-a by linarith]
    ring

theorem classification {a b c d Q : ℝ} (p : 0<Q) (t : a+b+c+d=4*Q)
    (gap : exp (a-Q)+exp (b-Q)+exp (c-Q)+exp (d-Q) ≠
      exp (Q-a)+exp (Q-b)+exp (Q-c)+exp (Q-d))
    (roots : ∀ x : ℝ,
      (x - (diagD ((exp Q)^8)-crossC ((exp Q)^8))) * cubic ((exp Q)^8) x = 0 ↔
      x=exp (a-Q)*unitR ((exp Q)^8) ∨ x=exp (b-Q)*unitR ((exp Q)^8) ∨
      x=exp (c-Q)*unitR ((exp Q)^8) ∨ x=exp (d-Q)*unitR ((exp Q)^8)) :
    Binary a b c d ↔ residual (exp Q)=0 := by
  have l : 1<exp Q := Real.one_lt_exp_iff.mpr p
  have k : 1<((exp Q)^8)^2 := one_lt_pow (one_lt_pow l (by norm_num)) (by norm_num)
  have z := sub_pos.mpr k
  have u : unitR ((exp Q)^8) ≠ 0 := by unfold unitR;positivity
  rw [pattern p t gap,←criterion l,roots]
  simp only [mul_left_inj' u,Real.exp_eq_exp]
  constructor <;> rintro (e|e|e|e)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

#print axioms pattern
#print axioms classification
end Words157
