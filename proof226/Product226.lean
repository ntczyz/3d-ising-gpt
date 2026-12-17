import Cycle226
set_option autoImplicit false
namespace Infra226
noncomputable section
variable {V W B C H : Type} [DecidableEq V] [DecidableEq W]
def box (A : V→V→ℝ) (D : W→W→ℝ) (v w : V×W) :=
  (if v.2=w.2 then A v.1 w.1 else 0)+(if v.1=w.1 then D v.2 w.2 else 0)

theorem boxPos (A : V→V→ℝ) (D : W→W→ℝ) (p : ∀i j,0≤A i j) (q : ∀i j,0≤D i j) :
    ∀i j,0≤box A D i j := by
  intro i j
  apply add_nonneg
  · split <;> first | exact p _ _ | exact le_rfl
  · split <;> first | exact q _ _ | exact le_rfl

theorem boxConn [Nonempty W] (A : V→V→ℝ) (D : W→W→ℝ) (p : ∀i j,0≤A i j) (q : ∀i j,0≤D i j)
    (c : Connected A) (e : Connected D) : Connected (box A D) := by
  intro z h
  have r (i : V) : ∃s,(fun j=>z (i,j))=fun _=>s := by
    apply e
    intro j k u
    apply h
    simp only [box,if_true]
    split <;> linarith only [u,p i i]
  choose v hv using r
  obtain ⟨t,m⟩ := c v (by
    intro i j u
    let k := Classical.arbitrary W
    have b : z (i,k)=z (j,k) := h _ _ (by
      simp only [box,if_true]
      split <;> linarith only [u,q k k])
    exact (congrFun (hv i) k).symm.trans (b.trans (congrFun (hv j) k)))
  refine ⟨t,?_⟩
  funext x
  exact (congrFun (hv x.1) x.2).trans (congrFun m x.1)

def axisOne (e : Bool×B≃V) (r : H≃B×W) : Bool×H≃V×W :=
  ((Equiv.refl Bool).prodCongr r).trans
    ((Equiv.prodAssoc Bool B W).symm.trans (e.prodCongr (Equiv.refl W)))

theorem cutOne (A : V→V→ℝ) (D : W→W→ℝ) (e : Bool×B≃V) (r : H≃B×W)
    (p : cutOK A e) : cutOK (box A D) (axisOne e r) := by
  classical
  have y (b c : Bool) (i j : H) :
      box A D (axisOne e r (b,i)) (axisOne e r (c,j))=
        (if (r i).2=(r j).2 then A (e (b,(r i).1)) (e (c,(r j).1)) else 0)+
        (if (b,(r i).1)=(c,(r j).1) then D (r i).2 (r j).2 else 0) := by
    change box A D (e (b,(r i).1),(r i).2) (e (c,(r j).1),(r j).2)=_
    simp only [box,Equiv.apply_eq_iff_eq]
  constructor
  · intro i j
    simp only [y,p.1,Prod.mk.injEq,true_and]
  · intro b i j w
    have a : (b,(r i).1)≠(!b,(r j).1) := by cases b <;> simp
    rw [y,if_neg a,add_zero]
    split
    · rename_i g
      exact p.2 b _ _ (fun u=>w (r.injective (Prod.ext u g)))
    · rfl

theorem commute (A : V→V→ℝ) (D : W→W→ℝ) (i j : W×V) :
    box A D (Equiv.prodComm _ _ i) (Equiv.prodComm _ _ j) = box D A i j := add_comm _ _

theorem axisEdge (A : V→V→ℝ) (D : W→W→ℝ) (p : IsReflective A B)
    (r : H≃B×W) (x y : V) (k : W) (xy : x≠y) (u : 0<A x y) :
    ∃ (f : Bool×H≃V×W) (b : Bool) (i : H),
      cutOK (box A D) f ∧ (x,k)=f (b,i) ∧ (y,k)=f (!b,i) := by
  obtain ⟨e,b,i,z,g,l⟩ := p x y u xy
  refine ⟨axisOne e r,b,r.symm (i,k),cutOne A D e r z,?_,?_⟩
  · change (x,k)=(e (b,(r (r.symm (i,k))).1),(r (r.symm (i,k))).2)
    rw [r.apply_symm_apply,g]
  · change (y,k)=(e (!b,(r (r.symm (i,k))).1),(r (r.symm (i,k))).2)
    rw [r.apply_symm_apply,l]

theorem boxGeo (A : V→V→ℝ) (D : W→W→ℝ) (p : IsReflective A B)
    (q : IsReflective D C) (r : H≃B×W) (s : H≃C×V) : IsReflective (box A D) H := by
  rintro ⟨i,j⟩ ⟨k,l⟩ u g
  simp only [box] at u
  by_cases h : j=l
  · subst l
    have y : i≠k := fun a=>g (Prod.ext a rfl)
    rw [if_pos rfl,if_neg y,add_zero] at u
    exact axisEdge A D p r i k j y u
  rw [if_neg h,zero_add] at u
  by_cases w : i=k
  · subst k
    rw [if_pos rfl] at u
    obtain ⟨e,b,x,d,a,c⟩ := axisEdge D A q s j l i h u
    refine ⟨e.trans (Equiv.prodComm _ _),b,x,?_,?_,?_⟩
    · constructor
      · intro y z
        simp only [Equiv.trans_apply,commute,d.1]
      · intro t y z m
        simp only [Equiv.trans_apply,commute,d.2 t y z m]
    · rw [Equiv.trans_apply,←a]
      rfl
    · rw [Equiv.trans_apply,←c]
      rfl
  rw [if_neg w] at u
  exact False.elim (lt_irrefl _ u)

#print axioms boxPos
#print axioms boxConn
#print axioms cutOne
#print axioms boxGeo
end
end Infra226
