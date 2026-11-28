import Local46
namespace Excess47

-- Index bounds from the isometric geodesic and a shared neighbor.
-- Neighbors on the geodesic have the same parity, hence distinct indices
-- differ by at least two. The detour through one site has length two.
theorem no_three_contacts (a b c : ℕ) (hab : a+2 ≤ b) (hbc : b+2 ≤ c)
    (hshortcut : c ≤ a+2) : False := by omega
theorem two_contacts (a b : ℕ) (hgap : a+2 ≤ b) (hshortcut : b ≤ a+2) :
    b=a+2 := by omega

-- On a four-cycle every edge subset of cardinality <=2 disconnects vertices.
theorem square_connected {A : Type*} [CommRing A] (a b c d : A) :
    (1+a)*(1+b)*(1+c)*(1+d) -
      (1+a+b+c+d+a*b+a*c+a*d+b*c+b*d+c*d)
      = a*b*c+a*b*d+a*c*d+b*c*d+a*b*c*d := by ring

-- Second-order elimination at a spectator that is allowed to repeat.
theorem repeated_site {A : Type*} [CommRing A] (y a b v w : A) (hy : y^3=0) :
    (1+y*a+y^2*b)*(1-y*v+y^2*(v^2-w)) =
    1+y*(a-v)+y^2*(b-w-v*(a-v)) := by
  calc _ = 1+y*(a-v)+y^2*(b-w-v*(a-v)) +
      y^3*(a*(v^2-w)-b*v+y*b*(v^2-w)) := by ring
       _ = _ := by rw [hy]; ring

theorem repeated_inverse {A : Type*} [CommRing A] (y v w : A) (hy : y^3=0) :
    (1+y*v+y^2*w)*(1-y*v+y^2*(v^2-w))=1 := by
  rw [repeated_site y v w v w hy]; ring
end Excess47
namespace Excess47
-- Contracting the two independent intermediate columns of the square:
-- each arm supplies e = weighted sum of xy, p = weighted sum of x+y.
theorem square_branches {A : Type*} [CommRing A] (x y z w : A) :
    x*y*z+x*y*w+x*z*w+y*z*w+x*y*z*w =
    (x*y)*(z+w)+(x+y)*(z*w)+(x*y)*(z*w) := by ring

theorem contract_square {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (e p : ι → A) :
    (∑ i ∈ s, ∑ j ∈ s, (e i*p j + p i*e j + e i*e j)) =
    2*(∑ i ∈ s, e i)*(∑ i ∈ s, p i)+(∑ i ∈ s, e i)^2 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
end Excess47
