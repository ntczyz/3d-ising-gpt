import Prefix151
import Fold151RankMean

/-! Insert a diagonal weight only on visits to a given prefix. Earlier
    eliminations transmit it exactly once, on the last transition. -/
open Finset Mirror150 Tile148 Pauli149 Return150 Fold151Rank
open scoped Matrix BigOperators
noncomputable section
namespace Restart151
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

theorem decorated (K : Sq J) (p : J → Bool) (d : J → ℝ)
    (keep : ∀ x, p x=false → d x=1) (R : ℕ) :
    cut (K * Matrix.diagonal d) p R = cut K p R * Matrix.diagonal d := by
  have h : (K*Matrix.diagonal d) * gate (off p)=K * gate (off p) := by
    ext i j
    simp only [gate,Matrix.mul_diagonal]
    cases e : p j <;> simp [off, e,keep]
  have g : Matrix.diagonal d * gate p = gate p * Matrix.diagonal d := by
    rw [gate,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext x
    exact mul_comm _ _
  rw [cut_sum,cut_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [first,first,h]
  simp only [mul_assoc,g]

theorem transmit (K : Mat I) (u : List I) (d : Config I → ℝ)
    (keep : ∀ i∈u, ∀ x, pin i x=false → d x=1) (R : ℕ) :
    process R (K * Matrix.diagonal d) u = process R K u * Matrix.diagonal d := by
  induction u generalizing K with
  | nil => rfl
  | cons i u ih =>
    rw [process,process,decorated K _ _ (keep i (by simp))]
    exact ih _ (fun j hj => keep j (List.mem_cons_of_mem _ hj))

def tilt (u w : List I) (a b : ℝ) (y : Config I) :=
  if active u y then b⁻¹ * a^(rank w y) else 1

theorem transport (K : Mat I) (u w : List I) (a b : ℝ) (R : ℕ) :
    process R (K * Matrix.diagonal (tilt u w a b)) (u++w) =
      process R (b⁻¹ • boost w (process R K u) a) w := by
  have keep : ∀ i ∈ u, ∀ x, pin i x=false → tilt u w a b x=1 := by
    intro i hi x hx
    have k : active u x ≠ true := by
      intro e
      have l := ((passed_iff _ u x).mp e).2 i hi
      simp [pin,l] at hx
    exact if_neg k
  rw [process_append,transmit _ _ _ keep]
  have supp := supported_process (K:=K) (s:=fun _ => true) R
    (by intro i j e; contradiction) u
  apply congrArg (fun A : Mat I => process R A w)
  ext i j
  rw [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,boost,tilt]
  cases e : active u j with
  | false => rw [supp _ j e]; ring
  | true => simp; ring

theorem tilt_test {t q z : ℝ} (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z) :
    let a := factor q D
    let L := loss (q^(D+2)) (n+1)
    ∃ α : ℝ, 0<α ∧ α≤L ∧
      test (n+2) (u++w) (T t q E * Matrix.diagonal (tilt u w a (2*a*α))) z ≤ 1 := by
  obtain ⟨α,v,ap,nn,hp,eig,b,st,_⟩ := prefix_upper ht lt hq hc E D hd u w nd all n root
  let A := process (n+2) (z • T t q E) u
  have good := still_valid t q z ht lt hq root.1 E u (Nat.succ_pos (n+1))
  have k : Kernel A w v α (q^(D+2)) :=
    ⟨good.nn,nn,hp,eig,ap,nd.of_append_right,st⟩
  obtain ⟨ha,hs⟩ := factor_spec q D (by linarith)
  refine ⟨α,ap,b,?_⟩
  rw [test,←Matrix.smul_mul,transport]
  exact (general_test k ha.le hs _).2

#print axioms decorated
#print axioms transport
#print axioms tilt_test
end Restart151
