import FourFunctions102
import PathSum102
import PathEnergy103

namespace StrictOdds103
open FourFunctions102

private theorem absorb (n : ℕ) (x y : Cube n) :
    join n (join n x y) y=join n x y ∧ meet n (join n x y) y=y ∧
    join n (meet n x y) y=y ∧ meet n (meet n x y) y=meet n x y := by
  induction n with
  | zero => cases y; simp [join,meet]
  | succ n ih =>
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    obtain ⟨h,k,l,m⟩ := ih x y
    cases a <;> cases b <;> simp [join,meet,h,k,l,m]

/-- Elimination preserves an arbitrary uniform lower bound on a conditional
endpoint odds ratio of a strictly positive MTP2 table. -/
theorem eliminate (n : ℕ) (w : Cube (n+2) → ℝ) (p : ∀ x, 0<w x)
    (lat : Lattice (n+2) w) (q : ℝ) (hq : 0≤q)
    (odds : ∀ x, q*w (false,true,x)*w (true,false,x) ≤
      w (true,true,x)*w (false,false,x)) :
    q*total n (fun x => w (false,true,x))*total n (fun x => w (true,false,x)) ≤
      total n (fun x => w (true,true,x))*total n (fun x => w (false,false,x)) := by
  let a (x : Cube n) := w (false,false,x)
  let b (x : Cube n) := w (false,true,x)
  let c (x : Cube n) := w (true,false,x)
  let d (x : Cube n) := w (true,true,x)
  have cross (x y : Cube n) : (q*b x)*c y ≤ d (join n x y)*a (meet n x y) := by
    let J := join n x y
    let M := meet n x y
    obtain ⟨h1,h2,h3,h4⟩ := absorb n x y
    have s1 : b x*b y ≤ b J*b M := lat (false,true,x) (false,true,y)
    have s2 := lat (false,true,J) (true,true,y)
    change b J*d y ≤ d (join n (join n x y) y)*b (meet n (join n x y) y) at s2
    rw [h1,h2] at s2
    have s3 := lat (false,true,M) (false,false,y)
    change b M*a y ≤ b (join n (meet n x y) y)*a (meet n (meet n x y) y) at s3
    rw [h3,h4] at s3
    have s4 : q*b y*c y ≤ d y*a y := odds y
    have pb (z : Cube n) : 0<b z := p _
    have pc (z : Cube n) : 0<c z := p _
    have hmul := mul_le_mul s2 s3 (mul_nonneg (pb _).le (p _).le)
      (mul_nonneg (p _).le (pb _).le)
    have t1 := mul_le_mul_of_nonneg_left s1 (mul_nonneg hq (pc y).le)
    have t2 := mul_le_mul_of_nonneg_right t1 (pb y).le
    have t3 := mul_le_mul_of_nonneg_right s4 (mul_nonneg (pb J).le (pb M).le)
    apply le_of_mul_le_mul_right (a:=b y*b y) _ (mul_pos (pb y) (pb y))
    change b J*d y*(b M*a y) ≤ d J*b y*(b y*a M) at hmul
    change _ ≤ d J*a M * _ 
    linarith only [t2,t3,hmul]
  have proof := four n (fun x => b x*q) c d a
    (fun x => ⟨mul_nonneg (p _).le hq,(p _).le,(p _).le,(p _).le⟩)
    (fun x y => by simpa only [mul_comm (b x) q] using cross x y)
  have lin : total n (fun x => b x*q) = total n b*q := by
    simpa using PathSum102.linear n b (fun _ => 0) q 0
  rw [lin,mul_comm (total n b) q] at proof
  exact proof

theorem total_nonneg (n : ℕ) (w : Cube n → ℝ) (h : ∀ x,0≤w x) : 0≤total n w := by
  induction n with
  | zero => exact h ()
  | succ _ ih => exact ih _ (fun x => add_nonneg (h (false,x)) (h (true,x)))

noncomputable def upper (K : ℝ) (n : ℕ) := 2^n*(Real.exp (6*K)*Real.exp (7*K)^n)
noncomputable def delta (K : ℝ) (n : ℕ) :=
  ((Real.exp K)^2-(Real.exp (-K))^2)^n/(upper K n)^2

theorem delta_pos (K : ℝ) (hk : 0<K) (n : ℕ) : 0<delta K n := by
  have e : Real.exp (-K)<Real.exp K := Real.exp_lt_exp.mpr (by linarith)
  have sq := mul_self_lt_mul_self (Real.exp_nonneg (-K)) e
  have diff : 0<Real.exp K^2-Real.exp (-K)^2 := by nlinarith only [sq]
  unfold delta upper
  positivity

theorem physical_odds (r : ℕ) (hr : 1≤r) (E : Finset Incident102.Edge)
    (mem : ∀ i, PathEnergy103.edge r i∈E) (out : Sparse57.Point → Bool) (K : ℝ) (hk : 0<K) :
    let W := PathEnergy103.cubicCell r E out K
    (1+delta K (r+3))*W false true*W true false ≤ W true true*W false false := by
  let n := r+3
  let h := PathEnergy103.inducedField r E out K
  have hf (j) : |h j|≤6*K := by
    have m := Degree103.magnitude r hr E out j
    change |-K * _| ≤ _
    rw [abs_mul,abs_neg,abs_of_pos hk]
    nlinarith [mul_le_mul_of_nonneg_left m hk.le]
  let P := PathSum102.partition K n h
  have pos (x y) : 0≤P x y := total_nonneg _ _
    (fun s => (PathSum102.micros_bound K hk.le n h hf x y s).1)
  have cap (x y) : P x y ≤ upper K n := PathSum102.cell_bound K hk.le n h hf x y
  have u : 0<upper K n := by unfold upper; positivity
  have prod := mul_le_mul (cap false true) (cap true false) (pos true false) u.le
  have mul := mul_le_mul_of_nonneg_left prod (delta_pos K hk n).le
  have num : delta K n*(upper K n*upper K n)=(Real.exp K^2-Real.exp (-K)^2)^n := by
    unfold delta
    rw [←sq,div_mul_cancel₀ _ (pow_ne_zero 2 u.ne')]
  rw [num] at mul
  have det := PathSum102.det_path K n h
  change P false false*P true true - P false true*P true false=_ at det
  have localBound : (1+delta K n)*P false true*P true false ≤ P true true*P false false := by
    linarith only [det,mul]
  let f := Real.exp (K*E.sum (Condition103.ext (Condition103.lookup r) out))
  have scaled := mul_le_mul_of_nonneg_left localBound (sq_nonneg f)
  dsimp only
  simp only [PathEnergy103.cubic_cell r hr E mem]
  change (1+delta K n)*(f*P false true)*(f*P true false) ≤ (f*P true true)*(f*P false false)
  linarith only [scaled]

theorem positive_total (n : ℕ) (w : Cube n → ℝ) (s : Cube n) (pos : 0<w s)
    (nn : ∀ x,0≤w x) : 0<total n w := by
  induction n with
  | zero => cases s; exact pos
  | succ n ih =>
    apply ih _ s.2 _ (fun x => add_nonneg (nn _) (nn _))
    rcases s with ⟨b,t⟩
    cases b
    · exact add_pos_of_pos_of_nonneg pos (nn _)
    · exact add_pos_of_nonneg_of_pos (nn _) pos

def constant : (n : ℕ) → Bool → Cube n
  | 0,_ => ()
  | n+1,x => (x,constant n x)

theorem first_const (n : ℕ) (x y : Bool) :
    PathEnergy103.draw (n+1) (constant (n+1) x) y 0=x := by
  induction n generalizing y with
  | zero => rfl
  | succ _ ih => exact ih x

theorem cubic_positive (r : ℕ) (hr : 1≤r) (E : Finset Incident102.Edge)
    (mem : ∀ i, PathEnergy103.edge r i∈E) (out : Sparse57.Point → Bool) (K : ℝ) (x y : Bool) :
    0<PathEnergy103.cubicCell r E out K x y := by
  rw [PathEnergy103.cubic_cell r hr E mem]
  apply mul_pos (Real.exp_pos _)
  apply positive_total _ _ (constant (r+3) x)
  · rw [PathEnergy103.path_weight,if_pos (first_const (r+2) x y)]
    exact Real.exp_pos _
  · intro s
    rw [PathEnergy103.path_weight]
    split_ifs <;> positivity

theorem outside_elimination (r m : ℕ) (hr : 1≤r) (E : Finset Incident102.Edge)
    (mem : ∀ i, PathEnergy103.edge r i∈E) (out : Cube m → Sparse57.Point → Bool)
    (K : ℝ) (hk : 0<K)
    (lat : Lattice (m+2) (fun z => PathEnergy103.cubicCell r E (out z.2.2) K z.1 z.2.1)) :
    let W := fun a b => total m (fun z => PathEnergy103.cubicCell r E (out z) K a b)
    (1+delta K (r+3))*W false true*W true false ≤ W true true*W false false :=
  eliminate m _ (fun _ => cubic_positive _ hr _ mem _ _ _ _) lat _
    (by linarith [delta_pos K hk (r+3)]) (fun z => physical_odds r hr E mem (out z) K hk)

end StrictOdds103



