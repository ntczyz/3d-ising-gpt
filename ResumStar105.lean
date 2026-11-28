import ClosedThermal105
namespace ResumStar105
noncomputable section
def t (u : ℝ) := 2*u/(1+u^2)
def c1 (x : ℝ) := x*(x^4+3*x^2+1)/(2*(x^2+1)*(3*x^2+1))
def c3 (x : ℝ) := -x^3/(4*(3*x^2+1))
def c5 (x : ℝ) := x^5/(2*(x^2+1)*(3*x^2+1))
def row (x : ℝ) := 6*|c1 x|+20*|c3 x|+6*|c5 x|
theorem normRow (x : ℝ) (hx : 0≤x) : row x=x*(11*x^2+3)/(3*x^2+1) := by
  have c : c3 x≤0 := by unfold c3; apply div_nonpos_of_nonpos_of_nonneg <;> first | positivity | exact neg_nonpos.mpr (pow_nonneg hx _)
  rw [row,abs_of_nonneg (show 0≤c1 x by unfold c1; positivity),abs_of_nonpos c,abs_of_nonneg (show 0≤c5 x by unfold c5; positivity)]
  unfold c1 c3 c5; field_simp; ring

theorem threshold (x : ℝ) (hx : 0≤x) : row x<1 ↔ 11*x^3-3*x^2+3*x-1<0 := by
  rw [normRow x hx,div_lt_iff (by positivity)]; constructor <;> intro h <;> nlinarith only [h]
theorem monotoneRow : MonotoneOn row (Set.Ici 0) := by
  intro a ha b hb ab
  rw [normRow a ha,normRow b hb,div_le_div_iff (by positivity) (by positivity)]
  have eqn : b*(11*b^2+3)*(3*a^2+1)-a*(11*a^2+3)*(3*b^2+1)=
    (b-a)*(33*a^2*b^2+11*(a^2+b^2)+2*a*b+3) := by ring
  have aa : 0≤a := ha
  have bb : 0≤b := hb
  have h := mul_nonneg (sub_nonneg.mpr ab) (show 0≤33*a^2*b^2+11*(a^2+b^2)+2*a*b+3 by positivity)
  linarith only [eqn,h]
theorem certified {x : ℝ} (hx : 0≤x) (h : x≤5/16) : row x≤5215/5296 := by
  have cap := monotoneRow hx (show 0≤(5/16:ℝ) by norm_num) h
  norm_num [normRow _ (by norm_num : (0:ℝ)≤5/16)] at cap
  exact cap
theorem fails : row (1/3)=19/18 := by rw [normRow _ (by norm_num)]; norm_num

def e : List ℝ → ℕ → ℝ
  | [], k => if k=0 then 1 else 0
  | x::xs, 0 => 1
  | x::xs, k+1 => e xs (k+1)+x*e xs k
def Q (x : ℝ) (xs : List ℝ) := c1 x*e xs 1+c3 x*e xs 3+c5 x*e xs 5
def W (u : ℝ) (xs : List ℝ) := (xs.map (fun y => 1+u*y)).prod
def den (u : ℝ) := (u^2+1)*(u^4+6*u^2+1)*(u^4+14*u^2+1)
def a1 (u : ℝ) := u*(u^8+16*u^6+46*u^4+16*u^2+1)
def a3 (u : ℝ) := -2*u^3*(u^4+6*u^2+1)
def a5 (u : ℝ) := 16*u^5
def num (u : ℝ) (xs : List ℝ) := a1 u*e xs 1+a3 u*e xs 3+a5 u*e xs 5
set_option maxHeartbeats 1500000 in
theorem counts (u : ℝ) (j : Fin 7) :
    let xs := List.replicate (6-j.val) (1:ℝ) ++ List.replicate j.val (-1:ℝ)
    (W u xs+W (-u) xs)*num u xs=den u*(W u xs-W (-u) xs) := by
  fin_cases j <;> norm_num [W,num,e,List.replicate,a1,a3,a5,den] <;> ring <;> simp

theorem rowU (u : ℝ) (hu : 0≤u) :
    (6*|a1 u|+20*|a3 u|+6*|a5 u|)/den u=row (t u) := by
  have p : 0≤t u := by unfold t; positivity
  rw [normRow _ p,abs_of_nonneg (show 0≤a1 u by unfold a1; positivity),
    abs_of_nonneg (show 0≤a5 u by unfold a5; positivity),
    abs_of_nonpos (show a3 u≤0 by unfold a3; nlinarith only [mul_nonneg (pow_nonneg hu 3) (show 0≤u^4+6*u^2+1 by positivity)])]
  unfold a1 a3 a5 den t
  field_simp; ring
@[simp] theorem zeroE (xs : List ℝ) : e xs 0=1 := by cases xs <;> rfl
theorem permE {xs ys : List ℝ} (p : xs.Perm ys) : ∀ k,e xs k=e ys k := by
  induction p with
  | nil => simp
  | cons v _ ih => intro k; cases k <;> simp [e,ih]
  | swap a b xs =>
    intro k
    rcases k with _|k
    · rfl
    rcases k with _|k <;> simp [e,zeroE] <;> ring
  | trans _ _ p q => exact fun k => (p k).trans (q k)
theorem permW {xs ys : List ℝ} (p : xs.Perm ys) (u : ℝ) : W u xs=W u ys := (p.map _).prod_eq
theorem sorted (xs : List ℝ) (signs : ∀ x∈xs,x=1 ∨ x= -1) :
    ∃ p q : ℕ,p+q=xs.length ∧ xs.Perm (List.replicate p 1 ++ List.replicate q (-1)) := by
  induction xs with
  | nil => exact ⟨0,0,rfl,List.Perm.nil⟩
  | cons x xs ih =>
    obtain ⟨p,q,sz,ord⟩ := ih (fun y hy => signs _ (List.mem_cons_of_mem _ hy))
    rcases signs x (List.mem_cons_self ..) with rfl|rfl
    · exact ⟨p+1,q,by simp; omega,by simpa [List.replicate_succ] using ord.cons 1⟩
    · refine ⟨p,q+1,by simp; omega,?_⟩
      simpa [List.replicate_succ] using (ord.cons (-1)).trans (List.perm_middle.symm)
theorem actual (u : ℝ) (xs : List ℝ) (six : xs.length=6) (signs : ∀ x∈xs,x=1 ∨ x= -1) :
    (W u xs+W (-u) xs)*num u xs=den u*(W u xs-W (-u) xs) := by
  obtain ⟨p,q,sz,h⟩ := sorted xs signs
  have hq : q<7 := by omega
  have cert := counts u ⟨q,hq⟩
  dsimp only at cert
  rw [show 6-q=p by omega] at cert
  simpa only [permW h, num,permE h] using cert
end
end ResumStar105
#print axioms ResumStar105.counts
