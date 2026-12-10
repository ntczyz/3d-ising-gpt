import BranchTrain144

namespace FilmCut144

/-- Determinant of the centre plus symmetric outer layer sector in a
three-layer free slab. The antisymmetric outer mode has eigenvalue h. -/
theorem three_layer_det {R : Type*} [CommRing R] (h t x : R) :
    (h-x)^2*(h+t^2-x)-2*t^2*(h-x) =
      (h-x)*((h-x)*(h+t^2-x)-2*t^2) := by ring

/-- Incoming horizontal at the outer/middle layers, then incoming vertical
pointing to the middle or to the outside. Horizontal denotes x or z. -/
theorem walk_converges :
    let t : ℚ := 11/50
    t*(3*271+374)<98/100*271 ∧ t*(3*351+2*249)<98/100*351 ∧
    t*(4*351+249)<98/100*374 ∧ t*(4*271)<98/100*249 := by norm_num

theorem two_layers :
    let t : ℚ := 11/50
    let a := 1-3*t+4*t^2
    (30185/100000:ℚ)^2<a^2-4*t^2 ∧
    (1-t^2)/(30185/100000)<3153/1000 ∧ 2*t/(a+30185/100000)<527/1000 ∧
    2*(527/1000:ℚ)^2<556/1000 ∧
    4*(t/(1-t^2))^2*(3153/1000)^2*(527/1000)^56/(1-(527/1000)^2)<78/10^17 := by
  norm_num

theorem three_layers :
    let t : ℚ := 1091/5000
    let h := 1-2*t+4*t^2
    let low := h+(t^2-619/1000)/2
    t^4+8*t^2<(619/1000:ℚ)^2 ∧ 2*t<low ∧
    (170/1000:ℚ)^2<low^2-4*t^2 ∧ (1-t^2)/(170/1000)<561/100 ∧
    2*t/(low+170/1000)<684/1000 ∧ 2*(684/1000:ℚ)^2<936/1000 ∧
    6*(t/(1-t^2))^2*(561/100)^2*(684/1000)^56/(1-(684/1000)^2)<108/10^10 := by
  norm_num

/-- Both cut switches preserve the full interior system. -/
theorem connected_difference {A : Type*} [AddCommGroup A] (p q r b : A) :
    p-(q+b)-(q+b)+(r+(b+b))=p-q-q+r := by abel

theorem weighted_film_at_one_hundred :
    let t : ℚ := 11/50
    6*(t/(1-t^2))^2*707^2*(5/8)^196/(1-(5/8)^2)<259/10^37 ∧
    8*(t/(1-t^2))^2*14187^2*(7/10)^196/(1-(7/10)^2)<736/10^25 := by
  norm_num

#print axioms three_layer_det
#print axioms walk_converges
#print axioms two_layers
#print axioms three_layers
#print axioms connected_difference
#print axioms weighted_film_at_one_hundred
end FilmCut144
