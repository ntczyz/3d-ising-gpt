import Single154Root
open Tile148 Pauli149 Mirror150 Channel154 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {J : Type*} [Fintype J] [DecidableEq J]

def left (f : J → J) (A : Sq J) : Sq J := fun x y => A (f x) y
def Reflects (A : Bit → Sq J) (f : J → J) := ∀ i j, A minus (f i) (f j)=A plus i j
def even (t : ℝ) (A : Bit → Sq J) (f : J → J) :=
  r t • A plus+s t • left f (A plus)
def comp (t : ℝ) (A : Bit → Sq J) (f : J → J) :=
  r t • A minus-s t • left f (A plus)

variable {f : J → J} {A : Bit → Sq J}

theorem swap_act (hf : Function.Involutive f) (h : Reflects A f) (u : J → ℝ) :
    A minus *ᵥ (u ∘ f) = (A plus *ᵥ u) ∘ f := by
  funext i
  change (∑ j,A minus i j*u (f j))=∑ j,A plus (f i) j*u j
  rw [←Equiv.sum_comp (Equiv.ofBijective _ hf.bijective)]
  change (∑ j,A minus i (f j)*u (f (f j)))=_
  have e (j : J) : A minus i (f j)=A plus (f i) j := by simpa only [hf i] using h (f i) j
  simp only [hf _,e]

theorem even_act (t : ℝ) (A : Bit → Sq J) (f : J → J) (u : J → ℝ) :
    even t A f *ᵥ u=r t • (A plus *ᵥ u)+s t • ((A plus *ᵥ u) ∘ f) := by
  funext i
  simp only [even,left,Matrix.mulVec,Matrix.dotProduct,Matrix.add_apply,Matrix.smul_apply,
    Pi.smul_apply,Pi.add_apply,Function.comp_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem pairing (hf : Function.Involutive f) (h : Reflects A f) (t z : ℝ) (u : J → ℝ) :
    Eig (even t A f) z u ↔ Pair t A z u (u ∘ f) := by
  unfold Eig Pair
  rw [even_act,swap_act hf h]
  constructor
  · intro p
    refine ⟨p.symm,?_⟩
    funext i
    have e := congrFun p.symm (f i)
    simpa only [Pi.smul_apply,Pi.add_apply,Function.comp_apply,hf _,add_comm] using e
  exact fun p => p.1.symm

theorem even_root (hf : Function.Involutive f) (h : Reflects A f) (t z : ℝ) :
    Root (transfer (V t) A) z ↔ Root (even t A f) z := by
  rw [root_pair]
  constructor
  · rintro ⟨hz,u,v,hu,hv,p,q⟩
    refine ⟨hz,u+v ∘ f,fun i => add_pos (hu _) (hv _),?_⟩
    have a : A plus *ᵥ (v ∘ f) = (A minus *ᵥ v) ∘ f := by
      have w := swap_act hf h (v ∘ f)
      rw [show (v ∘ f) ∘ f=v by funext i; simp [hf i]] at w
      funext i
      simpa only [Function.comp_apply,hf _] using congrFun w.symm (f i)
    unfold Eig
    rw [even_act,Matrix.mulVec_add,a,smul_add z,p]
    funext i
    have e := congrFun q (f i)
    simp only [Pi.smul_apply,Pi.add_apply,Function.comp_apply,hf _,smul_eq_mul] at e ⊢
    linarith only [e]
  rintro ⟨hz,u,hu,p⟩
  exact ⟨hz,u,u ∘ f,hu,fun i => hu _,(pairing hf h t z u).mp p⟩

theorem comp_even (hf : Function.Involutive f) (h : Reflects A f) (t : ℝ) :
    comp t A f * even t A f = t • (A minus * A plus) := by
  have e : A minus * left f (A plus)=left f (A plus) * A plus := by
    ext i j
    exact congrFun (swap_act hf h (fun x => A plus x j)) i
  have b : left f (A plus) * left f (A plus)=A minus * A plus := by
    ext i j
    change (∑ k,A plus (f i) k*A plus (f k) j) = ∑ k,A minus i k*A plus k j
    have q := congrFun (swap_act hf h (fun x => A plus (f x) j)) i
    simpa only [Matrix.mulVec,Matrix.dotProduct,Function.comp_apply,hf _] using q.symm
  unfold comp even
  simp only [sub_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,e,b]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linarith only [congrArg (fun x : ℝ => x*(A minus*A plus) i j) (diff t)]

theorem factor (hf : Function.Involutive f) (h : Reflects A f) (t z : ℝ) :
    (z • (1:Sq J)-comp t A f)*(z • (1:Sq J)-even t A f) =
     z^2 • (1:Sq J)-(r t*z) • (A plus+A minus)+t • (A minus*A plus) := by
  rw [sub_mul,mul_sub,mul_sub,comp_even hf h]
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul]
  ext i j
  simp only [even,comp,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

#print axioms pairing
#print axioms even_root
#print axioms comp_even
#print axioms factor
end Single154
