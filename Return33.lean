import Hidden31
import Mathlib.Algebra.Group.Hom.Basic
namespace Return33
variable {E : Type*} [AddCommMonoid E]
-- Histories are ordered newest first. The j-th term uses the j-th return operator.
def recover (A : E →+ E) : List E → E
  | [] => 0
  | x::xs => x+A (recover A xs)
def emit (A B : E →+ E) : List E → E
  | [] => 0
  | x::xs => B x+emit A (B.comp A) xs
theorem emit_eq (A B : E →+ E) (l : List E) : emit A B l=B (recover A l) := by
  induction l generalizing B with
  | nil => simp [emit,recover]
  | cons x xs ih => simp [emit,recover,ih]
def past (u : ℕ → E) : ℕ → List E
  | 0 => [u 0]
  | n+1 => u (n+1)::past u n
theorem free_return (T P Q : E →+ E) (split : ∀ x, P x+Q x=x)
    (w : ℕ → E) (hw : ∀ n, w (n+1)=T (w n)) (h0 : P (w 0)=w 0) (n : ℕ) :
    P (w (n+1))=emit (Q.comp T) (P.comp T) (past (fun j => P (w j)) n) := by
  have inv (k : ℕ) : recover (Q.comp T) (past (fun j => P (w j)) k)=w k := by
    induction k with
    | zero => simp [past,recover,h0]
    | succ k ih =>
      rw [past,recover,ih,hw k]
      exact split _
  rw [emit_eq,inv,hw n]
  rfl

abbrev State := ℕ → ℝ
def horizontal (t : ℝ) (w : State) : List ℕ → State
  | [] => w
  | e::es => fun m => horizontal t w es m+t*horizontal t w es (m ^^^ e)
theorem mono_input (t : ℝ) (ht : 0≤t) (w : State) (hw : ∀ m, 0≤w m) (es : List ℕ) :
    ∀ m, w m≤horizontal t w es m := by
  induction es with
  | nil => intro m; rfl
  | cons e es ih =>
    intro m
    exact (ih m).trans (le_add_of_nonneg_right (mul_nonneg ht ((hw _).trans (ih _))))
theorem with_edge (t : ℝ) (ht : 0≤t) (w : State) (hw : ∀ m, 0≤w m)
    (es : List ℕ) (e m : ℕ) (he : e∈es) : t*w (m ^^^ e)≤horizontal t w es m := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with he | he
    · subst a
      apply (mul_le_mul_of_nonneg_left (mono_input t ht w hw es _) ht).trans
      exact le_add_of_nonneg_left ((hw m).trans (mono_input t ht w hw es m))
    · exact (ih he).trans (le_add_of_nonneg_right (mul_nonneg ht ((hw _).trans (mono_input t ht w hw es _))))
def transfer (t : ℝ) (w : State) (m : ℕ) := t^(Hidden31.sourceSize m)*horizontal t w Hidden31.edges m
def keep (w : State) (m : ℕ) := if m &&& 186=m then w m else 0
def omit (w : State) (m : ℕ) := if m &&& 186=m then 0 else w m
def vac : State := fun m => if m=0 then 1 else 0
def hidden (t : ℝ) : ℕ → State
  | 0 => vac
  | n+1 => omit (transfer t (hidden t n))
theorem pos_history (t : ℝ) (ht : 0≤t) (n m : ℕ) : 0≤hidden t n m := by
  induction n generalizing m with
  | zero => simp [hidden,vac]; split <;> norm_num
  | succ n ih =>
    unfold hidden omit
    split
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg ht _) ((ih m).trans (mono_input t ht _ ih _ _))
theorem corner_stays (t : ℝ) (ht : 0≤t) (n : ℕ) :
    t^(2*n+3)≤hidden t (n+1) 6 := by
  have h6 : Hidden31.sourceSize 6=2 := by decide
  induction n with
  | zero =>
    change t^3≤t^(Hidden31.sourceSize 6)*horizontal t vac Hidden31.edges 6
    rw [h6,show t^3=t^2*(t*vac (6 ^^^ 6)) by simp [vac]; ring]
    exact mul_le_mul_of_nonneg_left (with_edge t ht vac (pos_history t ht 0) _ 6 6 (by decide)) (sq_nonneg _)
  | succ n ih =>
    change t^(2*(n+1)+3)≤t^(Hidden31.sourceSize 6)*horizontal t (hidden t (n+1)) Hidden31.edges 6
    rw [h6,show 2*(n+1)+3=2+(2*n+3) by omega,pow_add]
    exact mul_le_mul_of_nonneg_left (ih.trans (mono_input t ht _ (pos_history t ht _) _ _)) (sq_nonneg _)
theorem all_returns (t : ℝ) (ht : 0≤t) (n : ℕ) :
    t^(2*n+6) ≤ keep (transfer t (hidden t (n+1))) 34 := by
  change _≤t^(Hidden31.sourceSize 34)*horizontal t (hidden t (n+1)) Hidden31.edges 34
  rw [show Hidden31.sourceSize 34=2 by decide,show 2*n+6=2+(1+(2*n+3)) by omega,pow_add,pow_add,pow_one]
  have e := with_edge t ht _ (pos_history t ht (n+1)) _ 36 34 (by decide : 36∈Hidden31.edges)
  have key : 34 ^^^ 36=6 := by decide
  rw [key] at e
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (corner_stays t ht n) ht).trans e) (sq_nonneg _)
theorem horizontal_add (t : ℝ) (w v : State) (es : List ℕ) (m : ℕ) :
    horizontal t (w+v) es m=horizontal t w es m+horizontal t v es m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih => simp only [horizontal,ih]; ring
def T (t : ℝ) : State →+ State where
  toFun := transfer t
  map_add' := by intro w v; funext m; simp [transfer,horizontal_add,mul_add]
  map_zero' := by
    funext m
    have h := horizontal_add t 0 0 Hidden31.edges m
    simp only [zero_add] at h
    simp [transfer,show horizontal t 0 Hidden31.edges m=0 by linarith]
def P : State →+ State where
  toFun := keep
  map_add' := by intro w v; funext m; simp [keep]; split <;> simp_all
  map_zero' := by funext m; simp [keep]
def Q : State →+ State where
  toFun := omit
  map_add' := by intro w v; funext m; simp [omit]; split <;> simp_all
  map_zero' := by funext m; simp [omit]
def physical (t : ℝ) : ℕ → State
  | 0 => vac
  | n+1 => transfer t (physical t n)
theorem physical_free_return (t : ℝ) (n : ℕ) :
    P (physical t (n+1))=emit (Q.comp (T t)) (P.comp (T t))
      (past (fun j => P (physical t j)) n) := by
  apply free_return (T t) P Q
  · intro w; funext m; change keep w m+omit w m=w m
    unfold keep omit; split <;> simp
  · intro _; rfl
  · funext m
    change keep vac m=vac m
    by_cases h : m=0
    · subst m; rfl
    · simp [keep,vac,h]
def project (retained : Bool) (w : Hidden31.Table) := Hidden31.tab (fun k m =>
  if ((m &&& 186 == m) == retained) then Hidden31.atDegree w k m else 0)
def termSum (v w : Hidden31.Table) := Hidden31.tab fun k m =>
  Hidden31.atDegree v k m+Hidden31.atDegree w k m
def crossResidual (a b : Hidden31.Table) (s : ℕ) (k : ℕ) :=
  (List.range (k+1)).foldl (fun z j => z+Hidden31.atDegree a j s*Hidden31.atDegree b (k-j) 0
    -Hidden31.atDegree b j s*Hidden31.atDegree a (k-j) 0) (0:Int)
def headCoeff (a b : Hidden31.Table) (s d : ℕ) (c : Int) :=
  (List.range d).all (fun k => crossResidual a b s k==0) && crossResidual a b s d==c
theorem third_prediction :
    let f := Hidden31.layer
    let w := f Hidden31.emptyWeight
    let u := f w
    let a := project true (f (project true u))
    let b := project true (f (project false (f (project true w))))
    let c := project true (f (project false (f (project false w))))
    let truth := project true (f u)
    let guess := termSum a b
    termSum guess c=truth ∧ headCoeff truth guess 34 8 2=true ∧
      headCoeff truth guess 130 10 82=true ∧ headCoeff truth guess 170 12 16=true := by native_decide
def observed (w : Hidden31.Table) (m : ℕ) : List Int := Id.run do
  let mut out : Array Int := #[]
  for k in List.range 13 do
    let corr := (List.range k).foldl (fun c j =>
      c+Hidden31.atDegree w (k-j) 0 * out[j]!) (0:Int)
    out := out.push (Hidden31.atDegree w k m-corr)
  return out.toList
theorem third_values :
    let w := Hidden31.layer (Hidden31.layer (Hidden31.layer Hidden31.emptyWeight))
    observed w 34=[0,0,0,0,2,0,8,0,46,0,268,0,946] ∧
    observed w 130=[0,0,0,0,1,0,9,0,73,0,385,0,1061] ∧
    observed w 170=[0,0,0,0,0,0,0,0,7,0,50,0,349] := by native_decide
end Return33



