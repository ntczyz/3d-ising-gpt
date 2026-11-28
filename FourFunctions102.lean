import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FourFunctions102

def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def join : (n : ℕ) → Cube n → Cube n → Cube n
  | 0,_,_ => ()
  | n+1,x,y => (x.1 || y.1, join n x.2 y.2)
def meet : (n : ℕ) → Cube n → Cube n → Cube n
  | 0,_,_ => ()
  | n+1,x,y => (x.1 && y.1, meet n x.2 y.2)
def total : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0,f => f ()
  | n+1,f => total n (fun x => f (false,x)+f (true,x))

theorem crossed (x y A B : ℝ) (hx : x≤A) (hy : y≤A)
    (a : 0≤A) (b : 0≤B) (xy : x*y≤A*B) : x+y≤A+B := by
  by_cases h : A=0
  · linarith
  · have pos := lt_of_le_of_ne a (Ne.symm h)
    apply le_of_mul_le_mul_left (a:=A) _ pos
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

-- Self-contained finite four-functions inequality. The sole induction
-- step sums the last binary spin. All four functions are unnormalized.
theorem four (n : ℕ) (a b c d : Cube n → ℝ)
    (p : ∀ x, 0≤a x ∧ 0≤b x ∧ 0≤c x ∧ 0≤d x)
    (h : ∀ x y, a x*b y≤c (join n x y)*d (meet n x y)) :
    total n a * total n b ≤ total n c * total n d := by
  induction n with
  | zero => exact h () ()
  | succ n ih =>
    apply ih
    · intro x
      obtain ⟨a0,b0,c0,d0⟩ := p (false,x)
      obtain ⟨a1,b1,c1,d1⟩ := p (true,x)
      exact ⟨add_nonneg a0 a1, add_nonneg b0 b1, add_nonneg c0 c1, add_nonneg d0 d1⟩
    · intro x y
      let X := join n x y
      let Y := meet n x y
      let a0 := a (false,x); let a1 := a (true,x)
      let b0 := b (false,y); let b1 := b (true,y)
      let c0 := c (false,X); let c1 := c (true,X)
      let d0 := d (false,Y); let d1 := d (true,Y)
      have h00 : a0*b0≤c0*d0 := h (false,x) (false,y)
      have h11 : a1*b1≤c1*d1 := h (true,x) (true,y)
      have h01 : a0*b1≤c1*d0 := h (false,x) (true,y)
      have h10 : a1*b0≤c1*d0 := h (true,x) (false,y)
      have mix : a0*b1+a1*b0≤c1*d0+c0*d1 := by
        apply crossed _ _ _ _ h01 h10
          (mul_nonneg (p (true,X)).2.2.1 (p (false,Y)).2.2.2)
          (mul_nonneg (p (false,X)).2.2.1 (p (true,Y)).2.2.2)
        have prod := mul_le_mul h00 h11
          (mul_nonneg (p (true,x)).1 (p (true,y)).2.1)
          (mul_nonneg (p (false,X)).2.2.1 (p (false,Y)).2.2.2)
        linarith only [prod]
      change (a0+a1)*(b0+b1)≤(c0+c1)*(d0+d1)
      linarith only [mix,h00,h11]

def Lattice (n : ℕ) (w : Cube n → ℝ) :=
  ∀ x y, w x*w y≤w (join n x y)*w (meet n x y)

theorem fkg (n : ℕ) (w f g : Cube n → ℝ) (W : Lattice n w)
    (pw : ∀ x, 0≤w x) (pf : ∀ x, 0≤f x) (pg : ∀ x, 0≤g x)
    (mf : ∀ x y, f x≤f (join n x y)) (mg : ∀ x y, g y≤g (join n x y)) :
    total n (fun x => w x*f x)*total n (fun x => w x*g x) ≤
      total n (fun x => w x*f x*g x)*total n w := by
  apply four
  · intro x
    exact ⟨mul_nonneg (pw x) (pf x),mul_nonneg (pw x) (pg x),
      mul_nonneg (mul_nonneg (pw x) (pf x)) (pg x),pw x⟩
  · intro x y
    have normal := W x y
    have test := mul_le_mul (mf x y) (mg x y) (pg y) (pf _)
    have both := mul_le_mul normal test (mul_nonneg (pf x) (pg y))
      (mul_nonneg (pw _) (pw _))
    linarith only [both]

def read : (n : ℕ) → Cube n → ℕ → Bool
  | 0,_,_ => false
  | _+1,x,0 => x.1
  | n+1,x,i+1 => read n x.2 i

theorem read_join (n : ℕ) (x y : Cube n) (i : ℕ) :
    read n (join n x y) i = (read n x i || read n y i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact ih x.2 y.2 i

theorem read_meet (n : ℕ) (x y : Cube n) (i : ℕ) :
    read n (meet n x y) i = (read n x i && read n y i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i with
    | zero => rfl
    | succ i => exact ih x.2 y.2 i

def bond (p q : ℝ) (a b : Bool) := if a=b then p else q

theorem bond_lattice (n i j : ℕ) (p q : ℝ) (hq : 0≤q) (hpq : q≤p) :
    Lattice n (fun x => bond p q (read n x i) (read n x j)) := by
  intro x y
  simp only [read_join,read_meet]
  have sq : q*q≤p*p := mul_le_mul hpq hpq hq (hq.trans hpq)
  cases read n x i <;> cases read n x j <;> cases read n y i <;>
    cases read n y j <;> simp [bond,mul_comm,sq]

theorem local_lattice (n i : ℕ) (h : Bool → ℝ) :
    Lattice n (fun x => h (read n x i)) := by
  intro x y
  simp only [read_join,read_meet]
  cases read n x i <;> cases read n y i <;> simp [mul_comm]

private theorem prod_pos (l : List ℝ) (h : ∀ x∈l,0≤x) : 0≤l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact mul_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem weight_product (n : ℕ) (ws : List (Cube n → ℝ))
    (pos : ∀ w∈ws, ∀ x,0≤w x) (lat : ∀ w∈ws, Lattice n w) :
    Lattice n (fun x => (ws.map (fun w => w x)).prod) := by
  induction ws with
  | nil => intro _ _; simp
  | cons w ws ih =>
    have lt := ih (fun v h => pos v (by simp [h])) (fun v h => lat v (by simp [h]))
    intro x y
    have non (s : Cube n) : 0≤(ws.map (fun f => f s)).prod := by
      apply prod_pos
      intro v hv
      obtain ⟨f,h,rfl⟩ := List.mem_map.mp hv
      exact pos f (by simp [h]) s
    have v := mul_le_mul (lat w (by simp) x y) (lt x y)
      (mul_nonneg (non x) (non y))
      (mul_nonneg (pos w (by simp) _) (pos w (by simp) _))
    simp only [List.map_cons,List.prod_cons]
    linarith only [v]

-- No differentiation or externally imported correlation inequality is needed
-- to raise a boundary field. Its pointwise likelihood ratio is an
-- increasing, positive function of the adjacent spin.
theorem field_tilt (n : ℕ) (w f q : Cube n → ℝ) (W : Lattice n w)
    (pw : ∀ x,0≤w x) (pf : ∀ x,0≤f x) (pq : ∀ x,0≤q x)
    (mf : ∀ x y,f x≤f (join n x y)) (mq : ∀ x y,q y≤q (join n x y))
    (Z : 0<total n w) (Zq : 0<total n (fun x => w x*q x)) :
    total n (fun x => w x*f x)/total n w ≤
      total n (fun x => w x*f x*q x)/total n (fun x => w x*q x) := by
  exact (div_le_div_iff Z Zq).2 (fkg n w f q W pw pf pq mf mq)

theorem spin_tilt (n i : ℕ) (h : Bool → ℝ) (order : h false≤h true) :
    ∀ x y, h (read n y i)≤h (read n (join n x y) i) := by
  intro x y
  rw [read_join]
  cases read n x i <;> cases read n y i <;> simp [order]

theorem marginal_lattice (n : ℕ) (w : Cube (n+1) → ℝ)
    (pos : ∀ x,0≤w x) (lat : Lattice (n+1) w) :
    Lattice n (fun x => w (false,x)+w (true,x)) := by
  intro x y
  exact four 1 (fun v => w (v.1,x)) (fun v => w (v.1,y))
    (fun v => w (v.1,join n x y)) (fun v => w (v.1,meet n x y))
    (fun _ => ⟨pos _,pos _,pos _,pos _⟩)
    (fun v t => lat (v.1,x) (t.1,y))

theorem conditional_order (n : ℕ) (w : Cube (n+1) → ℝ)
    (lat : Lattice (n+1) w) (x y : Cube n)
    (hj : join n x y = y) (hm : meet n x y = x)
    (hx : 0 < w (false,x)+w (true,x)) (hy : 0 < w (false,y)+w (true,y)) :
    w (true,x)/(w (false,x)+w (true,x)) ≤
      w (true,y)/(w (false,y)+w (true,y)) := by
  have cross := lat (true,x) (false,y)
  change w (true,x)*w (false,y) ≤ w (true,join n x y)*w (false,meet n x y) at cross
  rw [hj,hm] at cross
  apply (div_le_div_iff hx hy).2
  linarith only [cross]

end FourFunctions102
