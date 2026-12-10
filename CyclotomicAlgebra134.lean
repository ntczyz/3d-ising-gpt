import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CyclotomicAlgebra134
def numerator5 {R : Type*} [CommRing R] (q : R) : R :=
  ((((((((((((((((62*q + (24704))*q + (744956))*q + (7800266))*q + (42232646))*q + (140488096))*q + (315102936))*q + (502163906))*q + (584856886))*q + (502163856))*q + (315102924))*q + (140488142))*q + (42232650))*q + (7800240))*q + (744960))*q + (24710))*q + (60))

theorem orderTwoRoot5 : numerator5 (-1 : ℚ) = 802*5*(1-(-1:ℚ))^4 := by
  norm_num [numerator5]

theorem orderThreeRoot5 {R : Type*} [CommRing R] (q : R) (h : 1+q+q^2 = 0) :
    9*numerator5 q = 32*5*(1-q)^8*(1+q)^5 := by
  have hp : 9*numerator5 q - 32*5*(1-q)^8*(1+q)^5 =
      ((((((((((((((558*q + (221778))*q + (6482268))*q + (63498188))*q + (310113838))*q + (890781158))*q + (1635029188))*q + (1993665608))*q + (1635021178))*q + (890784718))*q + (310117220))*q + (63495340))*q + (6482090))*q + (222490))*q + (380)) * (1+q+q^2) := by unfold numerator5; ring
  rw [h, mul_zero] at hp
  exact sub_eq_zero.mp hp

#print axioms orderTwoRoot5
#print axioms orderThreeRoot5

def numerator6 {R : Type*} [CommRing R] (q : R) : R :=
  ((((((((((((((((((((((((113*q + (94081))*q + (5007694))*q + (92201849))*q + (890830122))*q + (5434474251))*q + (23195710973))*q + (73787316808))*q + (182336768770))*q + (359897904840))*q + (578113098344))*q + (764851953908))*q + (839047890684))*q + (764851954048))*q + (578113098406))*q + (359897904750))*q + (182336768693))*q + (73787316839))*q + (23195711026))*q + (5434474251))*q + (890830098))*q + (92201845))*q + (5007701))*q + (94082))*q + (112))

theorem orderTwoRoot6 : numerator6 (-1 : ℚ) = 58983*3*(1-(-1:ℚ))^4 := by
  norm_num [numerator6]

theorem orderThreeRoot6 {R : Type*} [CommRing R] (q : R) (h : 1+q+q^2 = 0) :
    27*numerator6 q = 1984*3*(1-q)^8*(1+q)^7 := by
  have hp : 27*numerator6 q - 1984*3*(1-q)^8*(1+q)^7 =
      ((((((((((((((((((((((3051*q + (2537136))*q + (132667551))*q + (2354245236))*q + (21565500507))*q + (122811059034))*q + (481907636730))*q + (1387538858052))*q + (3053646262008))*q + (5276058304668))*q + (7279349094564))*q + (8095595397948))*q + (7279348514292))*q + (5276058722064))*q + (3053646545598))*q + (1387538368908))*q + (481907631885))*q + (122811345540))*q + (21565428597))*q + (2354155632))*q + (132703425))*q + (2549094))*q + (-2928)) * (1+q+q^2) := by unfold numerator6; ring
  rw [h, mul_zero] at hp
  exact sub_eq_zero.mp hp

#print axioms orderTwoRoot6
#print axioms orderThreeRoot6

end CyclotomicAlgebra134
