import Bridge151Ising
open scoped BigOperators Matrix
open Words151 Pauli149 Tile148 Local151 Finset Real
noncomputable section
namespace Bridge151
variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]

-- Field contributed by one incident edge, including the fixed boundary.
def neighbor (G : Graph S E) (x : Config S) (i : S) (e : E) :=
  if G.src e=some i then spin (bit x (G.dst e))
  else if G.dst e=some i then spin (bit x (G.src e)) else 0

def Ising (G : Graph S E) (K : ℝ) :=
  ∀ e b,
    G.bond e false b * exp (-(K * spin b)) = G.bond e true b * exp (K * spin b) ∧
    G.bond e b false * exp (-(K * spin b)) = G.bond e b true * exp (K * spin b)

theorem balance {G : Graph S E} {K : ℝ} (ferro : Ising G K) (x : Config S) (i : S) :
    field G x i false * exp (-(K * ∑ e, neighbor G x i e)) =
    field G x i true * exp (K * ∑ e, neighbor G x i e) := by
  simp only [field,mul_sum,←sum_neg_distrib,Real.exp_sum,←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  unfold site neighbor
  split
  · exact (ferro e _).1
  split
  · exact (ferro e _).2
  simp

theorem tanh_ratio {u v a : ℝ} (hu : 0<u) (hv : 0<v)
    (eq : u * exp (-a) = v * exp a) :
    (u-v)/(u+v) = tanh a := by
  rw [tanh_eq_sinh_div_cosh,div_eq_div_iff (add_pos hu hv).ne' (Real.cosh_pos _).ne',
    Real.sinh_eq,Real.cosh_eq]
  linarith

theorem total_field {G : Graph S E} {K : ℝ} (ferro : Ising G K) (x : Config S)
    (C : Finset S) (g : Config S → C → ℝ) :
    Total G C g x =
      ∑ i : C, ((spin (x i.val) - tanh (K * ∑ e, neighbor G x i.val e))/2) * g x i := by
  unfold Total gap
  apply sum_congr rfl
  intro i _
  rw [tanh_ratio (field_pos G x i.val false) (field_pos G x i.val true) (balance ferro x i.val)]

theorem physical_edges (K t : ℝ) (hc : compatible (exp K) t) (b : Bool) :
    edge t false b * exp (-(K*spin b)) = edge t true b * exp (K*spin b) ∧
    edge t b false * exp (-(K*spin b)) = edge t b true * exp (K*spin b) := by
  unfold compatible at hc
  cases b <;> norm_num [edge,spin,Real.exp_neg] <;> linarith

theorem horizontal_edges (K : ℝ) (b : Bool) :
    let f := fun x y : Bool => if x=y then exp K else (exp K)⁻¹
    f false b * exp (-(K*spin b)) = f true b * exp (K*spin b) ∧
    f b false * exp (-(K*spin b)) = f b true * exp (K*spin b) := by
  cases b <;> simp [spin,Real.exp_neg,mul_comm]

variable {I : Type*} [Fintype I] [DecidableEq I]
theorem slab_ising (K t : ℝ) (ht : 0<t) (lt : t<1) (hc : compatible (exp K) t)
    (E : Finset (I × I)) (m : ℕ) :
    Ising (slabGraph t (exp K) ht lt (exp_pos _) E m) K := by
  rintro ⟨j,_|_⟩ b
  · exact physical_edges K t hc b
  · exact horizontal_edges K b

#print axioms balance
#print axioms total_field
#print axioms slab_ising
end Bridge151
