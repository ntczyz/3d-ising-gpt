import TetraHidden131
namespace TetraReturn131
open TetraPort131 Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- Coordinates for the eight cube spins and five interior spins of an induced detour.
abbrev Vertex := (Bool × Fin 4) ⊕ Fin 5
abbrev P := Nat × Nat × Nat
def route : Fin 7 → P := ![(1,1,1),(1,2,1),(1,3,1),(0,3,1),(0,3,0),(0,2,0),(0,1,0)]
def line : Fin 7 → Vertex :=
  ![.inl (true,0),.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inl (true,2)]
def pos : Vertex → P
  | .inl i => let v := allCorners i; (v.1.toNat,v.2.1.toNat,v.2.2.toNat)
  | .inr j => ![(1,2,1),(1,3,1),(0,3,1),(0,3,0),(0,2,0)] j
def gap (m n : Nat) := (m-n)+(n-m)
def cubicNeighbor (p q : P) := gap p.1 q.1+gap p.2.1 q.2.1+gap p.2.2 q.2.2=1
def cubeEdge : Vertex → Vertex → Prop
  | .inl i,.inl j => i.1≠j.1 ∧ i.2≠j.2
  | _,_ => False
instance (i j : Vertex) : Decidable (cubeEdge i j) := by
  cases i <;> cases j <;> unfold cubeEdge <;> infer_instance
def routeEdge (i j : Vertex) := ∃ k : Fin 6,
  (i=line k.castSucc ∧ j=line k.succ) ∨ (j=line k.castSucc ∧ i=line k.succ)
theorem induced : Function.Injective pos ∧ ∀ p q : Vertex,
    cubicNeighbor (pos p) (pos q) ↔ cubeEdge p q ∨ routeEdge p q := by
  unfold Function.Injective cubicNeighbor routeEdge
  decide
theorem listed : ∀ k : Fin 7,pos (line k)=route k := by decide

variable {F : Type} [Field F]
def path (w : F) : Nat → Bool → Bool → F
  | 0,a,b => if a=b then 1 else 0
  | n+1,a,b => ∑ s : Bool,edge w a s * path w n s b
def same (w : F) := 1+15*w^2+15*w^4+w^6
def diff (w : F) := 6*w+20*w^3+6*w^5
theorem six (w : F) (a b : Bool) : path w 6 a b=if a=b then same w else diff w := by
  cases a <;> cases b <;> simp [path,Fintype.sum_bool,edge,same,diff] <;> ring

def augmented (w : F) (s : Fin 4 → Bool) :=
  ∑ h : Fin 4 → Bool,(∏ i,localWeight w s i (h i))*path w 6 (h 0) (h 2)
def effective (w z : F) (s : Fin 4 → Bool) :=
  ∑ h : Fin 4 → Bool,(∏ i,localWeight w s i (h i))*edge z (h 0) (h 2)
theorem replace_path (w : F) (hw : same w≠0) (s : Fin 4 → Bool) :
    augmented w s = same w*effective w (diff w/same w) s := by
  unfold augmented effective
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [six]
  by_cases eqn : h 0=h 2
  · simp only [edge,if_pos eqn,mul_one]; ring
  · simp only [edge,if_neg eqn]; field_simp [hw]

def spins : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
theorem collapse (w z : F) (s : Fin 4 → Bool) :
    let G := localWeight w s
    effective w z s=(G 0 false*G 2 false+G 0 true*G 2 true+
      z*(G 0 false*G 2 true+G 0 true*G 2 false))*
      (G 1 false+G 1 true)*(G 3 false+G 3 true) := by
  intro G
  have id := (spins.symm.sum_comp (fun h => (∏ i,G i (h i))*edge z (h 0) (h 2))).symm
  change (∑ h : Fin 4 → Bool,(∏ i,G i (h i))*edge z (h 0) (h 2))=_
  rw [id]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,Fin.prod_univ_four,spins,edge]
  ring

-- The five entries of the reflection- and spin-flip-symmetric flattening.
def aa (w z : F) := (w+1)^2*(w^2-w+1)^2*(w^6+2*w^3*z+1)
def bb (w z : F) := w^4*(w+1)^2*(w^2*z+2*w+z)
def cc (w z : F) := w^3*(w+1)^2*(w^2-w+1)*(w^2+2*w*z+1)
def dd (w z : F) := w^3*(w+1)^2*(w^4+w^3*z+w*z+1)
def ee (w z : F) := w^4*(w+1)^2*(w^2+2*w*z+1)
def block (a b c d e : F) : Four F := !![a,b,c,d;b,a,d,c;c,d,e,b;d,c,b,e]
theorem true_entries (w z : F) :
    flat (effective w z)=block (aa w z) (bb w z) (cc w z) (dd w z) (ee w z) := by
  have e0 : (Finset.univ.erase 0 : Finset (Fin 4))={1,2,3} := by decide
  have e1 : (Finset.univ.erase 1 : Finset (Fin 4))={0,2,3} := by decide
  have e2 : (Finset.univ.erase 2 : Finset (Fin 4))={0,1,3} := by decide
  have e3 : (Finset.univ.erase 3 : Finset (Fin 4))={0,1,2} := by decide
  ext i j
  change effective w z _=_
  rw [collapse]
  fin_cases i <;> fin_cases j <;>
    simp [pair,localWeight,e0,e1,e2,e3,edge,aa,bb,cc,dd,ee,block] <;> ring

theorem block_det (a b c d e : F) : (block a b c d e).det=
    ((a+b)*(e+b)-(c+d)^2)*((a-b)*(e-b)-(c-d)^2) := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_four]
  simp_rw [Matrix.det_fin_three]
  let d3 := fun (p q r s t u v w x : F) => p*t*x-p*u*w-q*s*x+q*u*v+r*s*w-r*t*v
  change (-1:F)^0*a*d3 a d c d e b c b e+(-1:F)^1*b*d3 b d c c e b d b e+
    (-1:F)^2*c*d3 b a c c d b d c e+(-1:F)^3*d*d3 b a d c d e d c b=_
  dsimp only [d3]
  ring

def common (w : F) := w^4*(1-w)^4*(w+1)^4*(w^2+1)
def evenPoly (w z : F) := w^6*z+w^6+4*w^5*z+4*w^5+9*w^4*z+5*w^4+
   2*w^3*z^2+8*w^3*z+6*w^3+9*w^2*z+5*w^2+4*w*z+4*w+z+1
def oddPoly (w z : F) := w^6+w^4+2*w^3*z+2*w^3+w^2+1
theorem feedback (w z : F) : (flat (effective w z)).det=
    (common w*evenPoly w z)*(common w*(1-z)*oddPoly w z) := by
  rw [true_entries,block_det]
  congr 1 <;> simp only [aa,bb,cc,dd,ee,common,evenPoly,oddPoly] <;> ring

theorem full_rank (w : ℝ) (hw : 0<w) (h1 : w<1) : 0<(flat (augmented w)).det := by
  let z := diff w/same w
  have hp : 0<same w := by unfold same; positivity
  have hd : 0<diff w := by unfold diff; positivity
  have hm : same w-diff w=(1-w)^6 := by unfold same diff; ring
  have _hz : 0<z := div_pos hd hp
  have hz1 : z<1 := (div_lt_one hp).mpr (by
    have h := pow_pos (sub_pos.mpr h1) 6; linarith only [hm,h])
  have matrix_eq : flat (augmented w)=same w • flat (effective w z) := by
    ext i j; exact replace_path _ hp.ne' _
  rw [matrix_eq,Matrix.det_smul,feedback]
  have c : 0<common w := by
    unfold common; exact mul_pos (mul_pos (mul_pos (pow_pos hw _) (pow_pos (sub_pos.mpr h1) _))
      (pow_pos (by linarith) _)) (by positivity)
  have f : 0<evenPoly w z := by unfold evenPoly; positivity
  have g : 0<oddPoly w z := by unfold oddPoly; positivity
  exact mul_pos (pow_pos hp _) (mul_pos (mul_pos c f) (mul_pos (mul_pos c (sub_pos.mpr hz1)) g))

theorem three_det_zero (u v : Fin 3 → Fin 4 → F) :
    Matrix.det (fun i j => ∑ t : Fin 3, u t i*v t j)=0 := by
  let L : Four F := fun i => ![u 0 i, u 1 i, u 2 i, 0]
  let R : Four F := ![v 0, v 1, v 2, 0]
  have eqn : (fun i j => ∑ t : Fin 3, u t i*v t j : Four F)=L*R := by
    ext i j
    simp [L,R,Matrix.mul_apply,Fin.sum_univ_four,Fin.sum_univ_three]
  rw [eqn,Matrix.det_mul,Matrix.det_eq_zero_of_row_eq_zero (A:=R) 3 (by intro j; rfl),mul_zero]

theorem no_three_after_return (w : ℝ) (hw : 0<w) (h1 : w<1) (u v : Fin 3 → Fin 4 → ℝ) :
    flat (augmented w) ≠ (fun i j => ∑ t : Fin 3,u t i*v t j) := by
  intro bad
  have h := full_rank w hw h1
  rw [bad,three_det_zero] at h
  exact (lt_irrefl _) h

end
end TetraReturn131
