import Words156Physical
open Mirror150 Finset Words155
open scoped Matrix BigOperators
noncomputable section
namespace Corner158
variable {X : Type*} [Fintype X] {A Q : Sq X} {α : ℝ} {h v : X → ℝ}

theorem same_vector (p : Pair A h α) (pos : ∀ i j,0<A i j)
    (e : A *ᵥ v=α • v) (o : X) (z : v o=0) : v=0 := by
  let f := fun i => v i / h i
  obtain ⟨i,_,m⟩ := exists_max_image univ f ⟨o,mem_univ _⟩
  have hi (j : X) : v j ≤ f i*h j :=
    (div_le_iff (p.pos j)).mp (m j (mem_univ j))
  have q : ∑ j,A i j*(f i*h j-v j)=0 := by
    simp only [mul_sub,sum_sub_distrib]
    have a : (∑ j,A i j*(f i*h j))=f i*(α*h i) := by
      rw [←p.eigen,mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    have b : ∑ j,A i j*v j=α*v i := congrFun e i
    rw [a,b,mul_left_comm,show f i*h i=v i from div_mul_cancel₀ _ (p.pos i).ne',sub_self]
  have d (j : X) : f i*h j=v j := by
    have k := (sum_eq_zero_iff_of_nonneg (s:=univ)
      (fun a _ => mul_nonneg (pos i a).le (sub_nonneg.mpr (hi a)))).mp q j (mem_univ j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (pos i j).ne')
  have u : f i=0 := (mul_eq_zero.mp ((d o).trans z)).resolve_right (p.pos o).ne'
  exact funext (fun j => by rw [←d j,u,zero_mul]; rfl)

theorem anchored (p : Pair A h α) (pos : ∀ i j,0<A i j)
    (comm : Q*A=A*Q) (o : X) (b : ℝ) (e : (Q *ᵥ h) o=b*h o) :
    Q *ᵥ h=b • h := by
  apply sub_eq_zero.mp
  apply same_vector p pos _ o
  · exact sub_eq_zero.mpr e
  have a : A *ᵥ h=α • h := funext p.eigen
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,←comm,←Matrix.mulVec_mulVec,a,
    Matrix.mulVec_smul,Matrix.mulVec_smul,a,smul_sub,smul_comm b α]

#print axioms same_vector
#print axioms anchored
end Corner158
