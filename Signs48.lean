import Reciprocal48

namespace Signs48

theorem sign_1_0 (v : ℝ) (hv : 0 < v) :
    -((v + 2)^2/(v^2*(v + 3)*(v + 4)^2)) < 0 := by apply neg_neg_of_pos; positivity

theorem sign_1_1 (v : ℝ) (hv : 0 < v) :
    -(2/(v^2*(v + 3)*(v + 4)^2)) < 0 := by apply neg_neg_of_pos; positivity

theorem sign_1_2 (v : ℝ) (hv : 0 < v) :
    -(2*(2*v^4 + 15*v^3 + 46*v^2 + 75*v + 48)/(v^2*(v + 2)*(v + 3)^2*(v + 4)^2)) < 0 := by apply neg_neg_of_pos; positivity

theorem sign_2_0 (v : ℝ) (hv : 0 < v) :
    -((v + 1)*(v^4 + 7*v^3 + 18*v^2 + 21*v + 11)/(v^3*(v + 2)^3*(v + 4)^3)) < 0 := by apply neg_neg_of_pos; positivity

theorem sign_2_1 (v : ℝ) (hv : 0 < v) :
    -((4*v^7 + 60*v^6 + 378*v^5 + 1297*v^4 + 2622*v^3 + 3135*v^2 + 2066*v + 583)/(v^3*(v + 2)^4*(v + 3)^3*(v + 4)^3)) < 0 := by apply neg_neg_of_pos; positivity

theorem sign_2_2 (v : ℝ) (hv : 0 < v) :
    -((2*v^6 + 26*v^5 + 137*v^4 + 376*v^3 + 572*v^2 + 463*v + 157)/(v^3*(v + 2)^3*(v + 3)^3*(v + 4)^3)) < 0 := by apply neg_neg_of_pos; positivity

theorem sign_2_3 (v : ℝ) (hv : 0 < v) :
    -(4*(2*v^14 + 48*v^13 + 523*v^12 + 3497*v^11 + 16570*v^10 + 61184*v^9 + 185419*v^8 + 461847*v^7 + 915753*v^6 + 1390329*v^5 + 1560162*v^4 + 1246246*v^3 + 670164*v^2 + 217707*v + 32259)/(v^3*(v + 1)*(v + 2)^4*(v + 3)^3*(v + 4)^3*(v^2 + 5*v + 5)^2)) < 0 := by apply neg_neg_of_pos; positivity

end Signs48
