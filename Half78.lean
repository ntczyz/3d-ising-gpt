import Galois78
namespace Half78

-- On the eta-eigenspace of J, add the two checker-related rows after extending each orbit.
theorem half_entry (a b c d j e w x : ℝ) :
    (a*x+b*(w*x))+(j*e)*(c*x+d*(w*x)) =
    (a+b*w+(j*e)*(c+d*w))*x := by ring

theorem cutoff : 2 * Nat.factorial 287 < Nat.factorial 288 := by native_decide
theorem stride : 1013*1021*1033 = 1068404009 := by decide

theorem signed_cycles : 1482%4=2 ∧ 1482%39=0 ∧ 1482%494=0 := by decide

-- On each opposite pair, the local quadratic turns into a squared difference.
theorem pair_disc (a b : ℝ) : (a+b)^2-4*(a*b)=(a-b)^2 := by ring
theorem between_pairs (a b c d : ℝ) (h : a*b=c*d) :
    (a-c)*(a-d)*(b-c)*(b-d) = a*b*((a+b)-(c+d))^2 := by
  have h1 : (a-c)*(a-d)=a*(a+b-(c+d)) := by nlinarith only [h]
  have h2 : (b-c)*(b-d)=b*(a+b-(c+d)) := by nlinarith only [h]
  calc
    _ = ((a-c)*(a-d))*((b-c)*(b-d)) := by ring
    _ = _ := by rw [h1,h2]; ring

theorem dense_specializations (y ε : ℝ) (pos : 0 < ε) :
    ∃ (m : ℤ) (n : ℕ),
      let q := (5+1068404009*(m:ℝ))/(23+1068404009*(n:ℝ))
      q ≤ y ∧ y < q+ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : 1 < (n:ℝ)*ε := (div_lt_iff pos).1 hn
  let D : ℝ := 23+1068404009*(n:ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  let x := (y*D-5)/1068404009
  refine ⟨⌊x⌋,n,?_⟩
  change (5+1068404009*(⌊x⌋:ℝ))/D ≤ y ∧ y < (5+1068404009*(⌊x⌋:ℝ))/D+ε
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  have hx : 1068404009*x=y*D-5 := by dsimp [x]; ring
  constructor
  · apply (div_le_iff hD).2
    linarith only [hx,lo]
  · have step : 1068404009 < ε*D := by dsimp [D]; nlinarith
    have h : y-ε < (5+1068404009*(⌊x⌋:ℝ))/D := by
      apply (lt_div_iff hD).2
      rw [sub_mul]
      linarith only [hx,hi,step]
    linarith
end Half78
