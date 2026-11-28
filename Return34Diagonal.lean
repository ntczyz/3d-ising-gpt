import Return34
namespace Return34Diagonal
open scoped BigOperators
abbrev Grid := Nat → Nat → Bool
def spin (a : Bool) : ℝ := if a then 1 else -1
def eps (i j : Nat) : ℝ := if (i+j)%2=0 then 1 else -1
def upper (L : Nat) := ((Finset.range L) ×ˢ (Finset.range L)).filter (fun p => p.1<p.2)
def factor (x : Grid) (p : Nat × Nat) := spin (x p.2 p.1)+eps p.1 p.2*spin (x p.1 p.2)
noncomputable def test (L : Nat) (x : Grid) := ∏ p ∈ upper L, factor x p
theorem eps_sq (i j : Nat) : (eps i j)^2=1 := by unfold eps; split <;> norm_num
theorem supported (L : Nat) (x : Grid) (hx : test L x≠0)
    (i j : Nat) (hi : i<L) (hj : j<L) : spin (x j i)=eps i j*spin (x i j) := by
  have above (a b : Nat) (ha : a<L) (hb : b<L) (hab : a<b) :
      spin (x b a)=eps a b*spin (x a b) := by
    have hmem : (a,b) ∈ upper L := by simp [upper,ha,hb,hab]
    have hn : factor x (a,b) ≠ 0 := by
      intro h
      exact hx (Finset.prod_eq_zero hmem h)
    simp only [factor] at hn
    unfold eps at *
    split at hn <;> rename_i e <;> simp [e] at hn ⊢ <;>
      cases u : x b a <;> cases v : x a b <;> simp_all [spin]
  rcases lt_trichotomy i j with z|z|z
  · exact above _ _ hi hj z
  · subst j
    have h : (i+i)%2=0 := by omega
    simp [eps,h]
  · have h := above _ _ hj hi z
    have sym : eps j i=eps i j := by simp [eps,Nat.add_comm]
    rw [sym] at h
    rw [h]
    calc spin (x j i) = 1*spin (x j i) := by ring
         _ = eps i j*(eps i j*spin (x j i)) := by rw [← mul_assoc,← sq,eps_sq]
theorem pair_weight (t : ℝ) (x : Grid) (L i j : Nat) (hx : test L x≠0)
    (hi : i<L) (hj : j+1<L) :
    (1+t*spin (x i j)*spin (x i (j+1)))*
    (1+t*spin (x j i)*spin (x (j+1) i))=1-t^2 := by
  rw [supported L x hx i j hi (by omega),supported L x hx i (j+1) hi hj]
  have h : eps i (j+1)= -eps i j := by
    unfold eps
    split <;> split <;> norm_num <;> omega
  rw [h]
  have hz (b : Bool) : spin b ^2=1 := by cases b <;> simp [spin]
  calc _ = 1+t*spin (x i j)*spin (x i (j+1))*(1-eps i j^2) -
        t^2*eps i j^2*spin (x i j)^2*spin (x i (j+1))^2 := by ring
       _ = _ := by rw [eps_sq,hz,hz]; ring
def edgePairs (L : Nat) := (Finset.range L) ×ˢ (Finset.range (L-1))
theorem single_level (L : Nat) (x : Grid) (t : ℝ) (hx : test L x≠0) :
    (∏ p ∈ edgePairs L, (1+t*spin (x p.1 p.2)*spin (x p.1 (p.2+1)))*
      (1+t*spin (x p.2 p.1)*spin (x (p.2+1) p.1)))=(1-t^2)^(L*(L-1)) := by
  calc _ = ∏ _p ∈ edgePairs L, (1-t^2) := by
         apply Finset.prod_congr rfl
         intro p hp
         rcases Finset.mem_product.mp hp with ⟨u,v⟩
         have h := Finset.mem_range.mp v
         exact pair_weight t x L p.1 p.2 hx (Finset.mem_range.mp u) (by omega)
       _ = _ := by simp [edgePairs,Finset.card_product]

-- If a test datum uses one spin per disjoint diagonal pair and k diagonal
-- spins, integrating independent vertical links multiplies it by t^(d+k).
theorem pair_average (t η a b : ℝ) :
    (((1+t*a)*(1+t*b)*(1+η) + (1+t*a)*(1-t*b)*(-1+η) +
    (1-t*a)*(1+t*b)*(1-η)+(1-t*a)*(1-t*b)*(-1-η))/4)=t*(b+η*a) := by ring
-- Prescribe arbitrary main-diagonal spins; all upper-triangular spins are +.
def extension (z : Nat → Bool) (i j : Nat) : Bool :=
  if i=j then z i else if i<j then true else decide ((i+j)%2=0)
theorem active (L : Nat) (z : Nat → Bool) : test L (extension z) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  change p.1<p.2 at h
  have h1 : p.1≠p.2 := by omega
  have h2 : p.2≠p.1 := by omega
  have h3 : ¬p.2<p.1 := by omega
  by_cases parity : (p.1+p.2)%2=0
  · have par : (p.2+p.1)%2=0 := by simpa [Nat.add_comm] using parity
    norm_num [factor,extension,h,h1,h2,h3,parity,par,spin,eps]
  · have par : ¬(p.2+p.1)%2=0 := by simpa [Nat.add_comm] using parity
    norm_num [factor,extension,h,h1,h2,h3,parity,par,spin,eps]
def rotated (L : Nat) (x : Grid) (i j : Nat) := x j (L-1-i)
theorem inactive_rotated (m : Nat) (hm : 0<m) (z : Nat → Bool)
    (h0 : z 0=true) (h1 : z (2*m)=false) :
    test (2*m+1) (rotated (2*m+1) (extension z))=0 := by
  by_contra hn
  have eq := supported _ _ hn 0 (2*m) (by omega) (by omega)
  have par : (0+2*m)%2=0 := by omega
  have red : 2*m+1-1=2*m := by omega
  simp [eps,par,rotated,red,extension,spin,h0,h1] at eq
theorem all_vertical (L : Nat) (x : Grid) (S : Finset Nat) (t : ℝ) :
    (∏ p ∈ upper L, t*factor x p)*(∏ i ∈ S, t*spin (x i i)) =
    t^((upper L).card+S.card)*(test L x*(∏ i ∈ S, spin (x i i))) := by
  simp only [Finset.prod_mul_distrib,Finset.prod_const,pow_add,test]
  ring
end Return34Diagonal




