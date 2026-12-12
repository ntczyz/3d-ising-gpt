import Single154Even
open Tile148 Pauli149 Mirror150 Channel154 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem reindex {X : Sq I} {Y : Sq J} (e : I ≃ J)
    (h : ∀ i j,X i j=Y (e i) (e j)) (v : I → ℝ) (i : I) :
    (X *ᵥ v) i=(Y *ᵥ (v ∘ e.symm)) (e i) := by
  unfold Matrix.mulVec Matrix.dotProduct
  rw [←Equiv.sum_comp e (fun y => Y (e i) y*(v ∘ e.symm) y)]
  simp only [h,Function.comp_apply,Equiv.symm_apply_apply]

theorem reindex_pow {X : Sq I} {Y : Sq J} (e : I ≃ J)
    (h : ∀ i j,X i j=Y (e i) (e j)) (v : I → ℝ) (n : ℕ) (i : I) :
    (X^n *ᵥ v) i=(Y^n *ᵥ (v ∘ e.symm)) (e i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,reindex e h]
    have p : (X^n *ᵥ v) ∘ e.symm = Y^n *ᵥ (v ∘ e.symm) := by
      funext j
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using ih (e.symm j)
    rw [p]

theorem reindex_root {X : Sq I} {Y : Sq J} (e : I ≃ J)
    (h : ∀ i j,X i j=Y (e i) (e j)) (z : ℝ) : Root X z ↔ Root Y z := by
  constructor
  · rintro ⟨hz,v,p,g⟩
    refine ⟨hz,v ∘ e.symm,fun _ => p _,?_⟩
    funext j
    have a := reindex e h v (e.symm j)
    rw [e.apply_symm_apply] at a
    exact a.symm.trans (congrFun g _)
  rintro ⟨hz,v,p,g⟩
  refine ⟨hz,v ∘ e,fun _ => p _,?_⟩
  funext i
  have a := reindex e h (v ∘ e) i
  rw [show (v ∘ e) ∘ e.symm=v by funext j; simp] at a
  exact a.trans (congrFun g _)

def split : Config (I ⊕ J) ≃ Config I × Config J where
  toFun x := (x ∘ Sum.inl,x ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := by cases p; rfl

def invert (x : Config I) : Config I := fun i => !(x i)

theorem inv_inv : Function.Involutive (invert (I:=I)) := by
  intro x; funext i; simp [invert]

theorem vertical (t : ℝ) (x y : Config I) : V t (invert x) (invert y)=V t x y := by
  apply prod_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [invert,hx,hy,edge,spin]

theorem horizontal (t : ℝ) (E : Finset (I×I)) (x : Config I) :
    plane t E (invert x)=plane t E x := by
  apply prod_congr rfl
  intro e _
  cases hx : x e.1 <;> cases hy : x e.2 <;> simp [invert,hx,hy,pair,spin]

/-- A bit separated from the rest, with no restriction on its incident edges. -/
def ports (t : ℝ) (E : Finset ((Unit⊕J)×(Unit⊕J))) (b : Bit) : Mat J :=
  fun x y => V t x y*plane t E (Sum.elim b y)

theorem ports_split (t : ℝ) (E : Finset ((Unit⊕J)×(Unit⊕J))) (x y : Config (Unit⊕J)) :
    forward t E x y=transfer (V t) (ports t E) (split x) (split y) := by
  rw [forward,Matrix.mul_diagonal,Bridge153.vertical,mul_assoc]
  have h : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)=y := split.left_inv y
  simp only [transfer,ports,split,Equiv.coe_fn_mk,h]

theorem ports_reflect (t : ℝ) (E : Finset ((Unit⊕J)×(Unit⊕J))) :
    Reflects (ports t E) invert := by
  intro i j
  have e : Sum.elim minus (invert j) = invert (Sum.elim (plus : Bit) j) := by
    funext x; cases x <;> rfl
  rw [ports,ports,e,vertical,horizontal]

theorem ports_root (t : ℝ) (E : Finset ((Unit⊕J)×(Unit⊕J))) (z : ℝ) :
    Root (forward t E) z ↔ Root (even t (ports t E) invert) z :=
  (reindex_root split (ports_split t E) z).trans (even_root inv_inv (ports_reflect t E) t z)

def contactGraph (G : Finset (J×J)) (i : J) := joined (∅ : Finset (Unit×Unit)) G (fun _ => i)
def contactPort (t : ℝ) (G : Finset (J×J)) (i : J) :=
  Channel154.attach t (∅ : Finset (Unit×Unit)) G (fun _ => i)

theorem port_eq (t : ℝ) (G : Finset (J×J)) (i : J) :
    ports t (contactGraph G i) = contactPort t G i := by
  funext a
  ext x y
  simp only [ports,contactGraph,joined_plane,contactPort,Channel154.attach,forward,Matrix.mul_diagonal,
    Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  ring

def read (t : ℝ) (G : Finset (J×J)) (i : J) (b : Config (Unit⊕J) → ℝ) (n : ℕ) (x : Config J) :=
  (forward t (contactGraph G i)^n *ᵥ b) (Sum.elim plus x)

theorem read_eq (t : ℝ) (G : Finset (J×J)) (i : J) (b : Config (Unit⊕J) → ℝ) (n : ℕ) :
    read t G i b n = observed (transfer (V t) (contactPort t G i)) plus (b ∘ split.symm) n := by
  funext x
  exact reindex_pow (I:=Config (Unit⊕J)) (J:=Bit × Config J) split
    (forward_transfer t ∅ G (fun _ => i)) b n (Sum.elim plus x)

theorem single_second (t : ℝ) (G : Finset (J×J)) (i : J) (b : Config (Unit⊕J) → ℝ) (n : ℕ) :
    read t G i b (n+2) =
      r t • ((contactPort t G i plus+contactPort t G i minus) *ᵥ read t G i b (n+1)) -
      t • ((contactPort t G i minus*contactPort t G i plus) *ᵥ read t G i b n) := by
  simp only [read_eq]
  exact second _ _ _ _

theorem single_root {t : ℝ} (lt : t<1) (G : Finset (J×J)) (i : J) (z : ℝ) :
    Root (forward t (contactGraph G i)) z ↔ 0<z ∧ ∃ u,(∀ k,0<u k) ∧
      Pencil t (contactPort t G i) z u ∧ Guard t (contactPort t G i) z u :=
  (reindex_root split (forward_transfer t ∅ G (fun _ => i)) z).trans (root_pencil lt _ _)

#print axioms ports_root
#print axioms port_eq
#print axioms single_second
#print axioms single_root
end Single154
