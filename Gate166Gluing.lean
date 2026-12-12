import Gate166Orbit
open Gate165 Vacuum166 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid166
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

def cost (L : Layout B V) (t : ℝ) (z : State V) (b : B) (r : Tag) :=
  amplitude t (z ∘ L b) (mask r)

theorem sector_point (L : Layout B V) (t : ℝ) {z x : State V}
    (h : x ∈ fiber (record L) z) (b : B) :
    cube t (x ∘ L b) = harmonics mask (cost L t z) b (x ∘ L b) := by
  rw [local_terms,harmonics]
  refine sum_congr rfl (fun r _ => ?_)
  have A := same L h b .whole
  have X := same L h b .east
  have Y := same L h b .north
  have Z := same L h b .up
  simp only [shape] at A X Y Z
  simp only [cost,amplitude,A,X,Y,Z]

theorem sector (L : Layout B V) (t : ℝ) (z : State V) :
    (∑ x ∈ fiber (record L) z,∏ b,cube t (x ∘ L b)) =
    kept L mask (cost L t z) z * ((kernel (record L)).card : ℝ) := by
  rw [←project_terms]
  exact sum_congr rfl (fun _ h => prod_congr rfl (fun b _ => sector_point L t h b))

def label (L : Layout B V) (x : State V) := fun i => record L i x
def labels (L : Layout B V) := univ.image (label L)
def leader (L : Layout B V) (s : B × Face → ℝ) : State V :=
  if w : ∃ x,label L x=s then Classical.choose w else nilState V

theorem partition (L : Layout B V) (f : State V → ℝ) :
    ∑ x,f x=∑ s ∈ labels L,∑ x ∈ fiber (record L) (leader L s),f x := by
  have u : ∀ x ∈ univ,label L x ∈ labels L := fun x h => mem_image.mpr ⟨x,h,rfl⟩
  rw [←sum_fiberwise_of_maps_to u f]
  apply sum_congr rfl
  intro s hs
  obtain ⟨y,_,rfl⟩ := mem_image.mp hs
  have w : ∃ x,label L x=label L y := ⟨y,rfl⟩
  have d : label L (leader L (label L y))=label L y := by
    rw [leader,dif_pos w]
    exact Classical.choose_spec w
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [fiber,mem_filter,mem_univ,true_and]
  exact ⟨fun p => congrFun (p.trans d.symm),fun p => (show label L x = label L (leader L (label L y)) from funext p).trans d⟩

def reduced (L : Layout B V) (t : ℝ) :=
  (∑ s ∈ labels L,kept L mask (cost L t (leader L s)) (leader L s)) *
    ((kernel (record L)).card : ℝ)

theorem collect (L : Layout B V) (t : ℝ) :
    (∑ x : State V,∏ b,cube t (x ∘ L b))=reduced L t := by
  rw [partition L,reduced,sum_mul]
  exact sum_congr rfl (fun _ _ => sector L t _)

open Grid165 Real
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

theorem original (e : Motion I J H) (K : ℝ) (m : Block I J H → Axis) :
    Z e K=(cosh K)^(3*Fintype.card (Site I J H))*2^Fintype.card (Site I J H)*
      reduced (layout e m) (tanh K) := by
  have q : cube (tanh K)=fromPairs (tanh K) := funext (two_sectors _)
  rw [shared e K m,←collect,←q]

#print axioms sector
#print axioms partition
#print axioms collect
#print axioms original
end Grid166
