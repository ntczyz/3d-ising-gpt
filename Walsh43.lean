import Slope43
namespace Walsh43
open BigOperators
variable {ι X : Type*}
def subsets (sites : List ι) : List (List ι) :=
  match sites with
  | [] => [[]]
  | i::rest => let a := subsets rest; a ++ a.map (i::·)
def ch (spin : ι → ℝ) (s : List ι) := (s.map spin).prod

theorem add_spin (sites : List ι) (sx sy : ι → ℝ) (t : ℝ) :
  ((subsets sites).map (fun s => t^s.length * ch sx s * ch sy s)).sum =
    (sites.map (fun i => 1+t*sx i*sy i)).prod := by
  induction sites with
  | nil => simp [subsets,ch]
  | cons i rest ih =>
    simp only [subsets,List.map_append,List.sum_append,List.map_map,List.map_cons,List.prod_cons]
    rw [← ih]
    have add : ((subsets rest).map ((fun s => t^s.length * ch sx s * ch sy s) ∘ (i::·))).sum =
        (t*sx i*sy i)*((subsets rest).map (fun s => t^s.length * ch sx s * ch sy s)).sum := by
      generalize subsets rest = ls
      induction ls with
      | nil => simp
      | cons a ls hh =>
        simp only [List.map_cons,List.sum_cons]
        rw [hh]
        simp only [Function.comp_apply,List.length_cons,ch,List.map_cons,List.prod_cons,pow_succ]
        ring
    rw [add]; ring

theorem square_term (xs : Finset X) (f a : X → ℝ) :
    (∑ x ∈ xs, f x*a x)^2 =
    ∑ x ∈ xs, ∑ y ∈ xs, (f x*f y)*(a x*a y) := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _hy
  ring

-- Exchange the two configuration sums and the source-index sum.
theorem gram (xs : Finset X) (f : X → ℝ) (spin : X → ι → ℝ) (t : ℝ) (ls : List (List ι)) :
    (ls.map (fun s => t^s.length*(∑ x ∈ xs, f x*ch (spin x) s)^2)).sum =
    ∑ x ∈ xs, ∑ y ∈ xs, (f x*f y)*(ls.map
      (fun s => t^s.length*ch (spin x) s*ch (spin y) s)).sum := by
  induction ls with
  | nil => simp
  | cons s ls ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
    rw [ih,square_term,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _hy
    ring

theorem physical_gram (xs : Finset X) (f : X → ℝ) (spin : X → ι → ℝ) (t : ℝ) (sites : List ι) :
    ((subsets sites).map (fun s => t^s.length*(∑ x ∈ xs, f x*ch (spin x) s)^2)).sum =
    ∑ x ∈ xs, ∑ y ∈ xs, (f x*f y)*(sites.map (fun i => 1+t*spin x i*spin y i)).prod := by
  rw [gram]
  simp only [add_spin]
end Walsh43

