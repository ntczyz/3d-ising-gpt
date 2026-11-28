import TreeJet132
import TreeRealRatio132
import WalkEnergy131
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TreeDerivative132
open TreeRealRatio132 WalkConvergence131 TreeJet132 Filter
noncomputable section

def speed (w : ℝ) := minus w/plus w
def amp (w : ℝ) := (1+w^6-minus w)/(plus w-minus w)
def normalizedQ (n : Nat) (w : ℝ) := amp w+(1-amp w)*speed w^n

theorem gap (w : ℝ) (h : 0<w) : 0<plus w-minus w := by
  have pos : 0<discr w := by unfold discr; positivity
  have r := Real.sqrt_pos.mpr pos
  unfold plus minus
  linarith

theorem dominant (w : ℝ) (hw : 0<w) (small : w<1) :
    0<amp w ∧ 0≤speed w ∧ speed w<1 := by
  have l1 := plus_one w hw.le small.le
  have lpos : 0<plus w := by linarith only [l1]
  have m1 : minus w≤1 := by linarith only [(roots w).1,pow_le_one 4 hw.le small.le,l1]
  have m0 : 0≤minus w := by
    have idn := (roots w).2
    have b0 := (b_bounds w hw.le small.le).1
    exact nonneg_of_mul_nonneg_right (idn.symm ▸ b0) lpos
  exact ⟨div_pos (by linarith only [pow_pos hw 6,m1]) (gap w hw),div_nonneg m0 lpos.le,
    (div_lt_one lpos).mpr (by linarith only [gap w hw])⟩

theorem two_modes (w : ℝ) (hw : 0<w) (n : Nat) :
    q w n=amp w*plus w^n+(1-amp w)*minus w^n := by
  have d0 := (gap w hw).ne'
  have recurrenceMode (z : ℝ) (hz : z^2=(1+w^4)*z-b w) (n : Nat) :
      z^(n+2)=(1+w^4)*z^(n+1)-b w*z^n := by
    rw [pow_add,hz,pow_succ]; ring
  have high : plus w^2=(1+w^4)*plus w-b w := by rw [←(roots w).1,←(roots w).2]; ring
  have low : minus w^2=(1+w^4)*minus w-b w := by rw [←(roots w).1,←(roots w).2]; ring
  let law := fun n : Nat => q w n=amp w*plus w^n+(1-amp w)*minus w^n
  have both (n : Nat) : law n ∧ law (n+1) := by
    induction n with
    | zero =>
      constructor
      · change q w 0=_
        rw [(initial w).1]; simp
      · change q w 1=_
        rw [(initial w).2]
        simp only [pow_one,amp]
        field_simp [d0]; ring
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      change q w (n+2)=_
      rw [recurrence w n,ih.2,ih.1,recurrenceMode _ high,recurrenceMode _ low]
      ring
  exact (both n).1

theorem scaled (w : ℝ) (hw : 0<w) (small : w<1) (n : Nat) :
    q w n=plus w^n*normalizedQ n w := by
  have non : plus w≠0 := by linarith only [plus_one w hw.le small.le]
  rw [two_modes w hw n,normalizedQ,speed,div_pow]
  field_simp [non]

theorem regular (w : ℝ) (hw : 0<w) (small : w<1) :
    DifferentiableAt ℝ plus w ∧ DifferentiableAt ℝ minus w ∧ DifferentiableAt ℝ amp w ∧ DifferentiableAt ℝ speed w := by
  have l0 : plus w≠0 := by linarith only [plus_one w hw.le small.le]
  have d0 : discr w≠0 := (show 0<discr w by unfold discr; positivity).ne'
  have g0 := (gap w hw).ne'
  have sq : DifferentiableAt ℝ (fun z : ℝ => Real.sqrt (discr z)) w :=
    (show DifferentiableAt ℝ discr w by unfold discr; fun_prop).sqrt d0
  have a4 : DifferentiableAt ℝ (fun z : ℝ => 1+z^4) w := by fun_prop
  have a6 : DifferentiableAt ℝ (fun z : ℝ => 1+z^6) w := by fun_prop
  have p : DifferentiableAt ℝ plus w := (a4.add sq).div_const 2
  have m : DifferentiableAt ℝ minus w := (a4.sub sq).div_const 2
  exact ⟨p,m,(a6.sub m).div (p.sub m) g0,m.div p l0⟩

theorem norm_positive (w : ℝ) (hw : 0<w) (small : w<1) (n : Nat) : 0<normalizedQ n w := by
  have source := qpos w n hw.le
  rw [scaled w hw small n] at source
  exact pos_of_mul_pos_right source (pow_nonneg (by linarith only [plus_one w hw.le small.le]) _)

theorem norm_jet (w : ℝ) (hw : 0<w) (small : w<1) :
    Converges normalizedQ amp w := by
  obtain ⟨_,_,damp,dsp⟩ := regular w hw small
  obtain ⟨_,lo,hi⟩ := dominant w hw small
  have j := (Converges.fixed damp).add ((Converges.fixed (differentiableAt_const (1:ℝ) |>.sub damp)).mul
    (vanishing_powers speed dsp lo hi))
  exact j.congr (fun _ => Filter.EventuallyEq.rfl) (by filter_upwards with x; simp)

theorem ratio_jet (w : ℝ) (hw : 0<w) (small : w<1) :
    Converges (fun n z => ratio z n) plus w := by
  have h := norm_jet w hw small
  have d := regular w hw small
  have temp := (Converges.fixed d.1).mul (h.shift.div h (fun n => (norm_positive w hw small n).ne') (dominant w hw small).1.ne')
  apply temp.congr
  · intro n
    filter_upwards [lt_mem_nhds hw,gt_mem_nhds small] with x hx hx1
    rw [ratio,scaled x hx hx1 (n+1),scaled x hx hx1 n,pow_succ]
    have non : plus x≠0 := by linarith only [plus_one x hx.le hx1.le]
    field_simp [non,(norm_positive x hx hx1 n).ne']
    ring
  · filter_upwards [lt_mem_nhds hw,gt_mem_nhds small] with x hx hx1
    simp [(dominant x hx hx1).1.ne']

theorem port_jet (w : ℝ) (hw : 0<w) (small : w<1) :
    Converges (fun n z => port z n) portLimit w := by
  have l0 : plus w≠0 := by linarith only [plus_one w hw.le small.le]
  have non (n : Nat) : ratio w n≠0 := by linarith only [ratio_one w n hw.le]
  have j := (Converges.fixed (differentiableAt_const (1:ℝ))).add
    ((Converges.fixed (show DifferentiableAt ℝ (fun x : ℝ => x^2-1) w by fun_prop)).div (ratio_jet w hw small) non l0)
  have tail : Converges (fun n z => port z (n+1)) portLimit w := by
    apply j.congr
    · intro n; filter_upwards [lt_mem_nhds hw] with x hx
      rw [port_succ x n hx.le]; ring
    · filter_upwards with x; unfold portLimit; ring
  refine ⟨fun n => ?_,tail.final,port_tends w hw.le small.le,(tendsto_add_atTop_iff_nat 1).mp tail.derivatives⟩
  cases n with
  | zero => simp only [port_zero]; fun_prop
  | succ n => exact tail.each n

theorem corner_jet (w : ℝ) (hw : 0<w) (small : w<1) :
    Converges (fun n z => cubeRatio z n) (fun z => correction z (portLimit z)) w := by
  have p := port_jet w hw small
  have one := Converges.fixed (differentiableAt_const (x:=w) (1:ℝ))
  have z2 := Converges.fixed (show DifferentiableAt ℝ (fun z : ℝ => z^2) w by fun_prop)
  have z4 := Converges.fixed (show DifferentiableAt ℝ (fun z : ℝ => z^4) w by fun_prop)
  have z6 := Converges.fixed (show DifferentiableAt ℝ (fun z : ℝ => z^6) w by fun_prop)
  have num := (one.add (p.pow 3)).mul ((one.add (p.mul z4)).pow 3)
  have den := ((one.add ((p.pow 2).mul z2)).pow 3).mul (one.add z6)
  have expr := num.div den (fun _ => by positivity) (by positivity)
  apply expr.congr _ Filter.EventuallyEq.rfl
  intro n
  filter_upwards [lt_mem_nhds hw] with x hx
  exact finite_corner x n hx

def limitRatio (w : ℝ) := correction w (portLimit w)
def finiteGain (n : Nat) (w : ℝ) := 2*w*deriv (fun z => Real.log (cubeRatio z n)) w
def limitingGain (w : ℝ) := 2*w*deriv (fun z => Real.log (limitRatio z)) w

theorem energy_limit (w : ℝ) (hw : 0<w) (small : w<1) :
    Tendsto (fun n => finiteGain n w) atTop (nhds (limitingGain w)) := by
  have jet := corner_jet w hw small
  have pos (n : Nat) : cubeRatio w n≠0 := by
    rw [finite_corner w n hw,correction]
    have non := port_nonneg w n hw.le
    positivity
  have nz : limitRatio w≠0 := by
    unfold limitRatio correction
    have non := limit_nonneg w hw.le small.le
    positivity
  have dfinite (n : Nat) : finiteGain n w=
      2*w*(deriv (fun x => cubeRatio x n) w/cubeRatio w n) := by
    rw [finiteGain,((jet.each _).hasDerivAt.log (pos n)).deriv]
  have dlimit : limitingGain w=2*w*(deriv limitRatio w/limitRatio w) := by
    exact congrArg (fun y => 2*w*y) ((jet.final.hasDerivAt.log nz).deriv)
  simp only [dfinite,dlimit]
  exact (jet.derivatives.div jet.values nz).const_mul _

#print axioms energy_limit

end
end TreeDerivative132
