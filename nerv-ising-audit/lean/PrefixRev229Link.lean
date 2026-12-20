import AbfUpper

open Cubic Cubic.Switch Finset
open private graph Vertex Edge from Switch.Torus
noncomputable section
namespace Rev229

variable {N r : ℕ} [NeZero N] {K h : ℝ}

def vertexAt (N : ℕ) [NeZero N] {r : ℕ} (x : ↥(Plus.box r)) : Vertex N :=
  some (Plus.pos 0 x.val)

def bondAt (N : ℕ) [NeZero N] {r : ℕ} (e : ↥(Plus.box r) × Fin 3) : Edge N :=
  Sum.inl (Plus.pos 0 e.1.val,e.2)

def innerLinks (N : ℕ) [NeZero N] (r : ℕ) : Finset (Edge N) :=
  ((univ : Finset (↥(Plus.box r) × Fin 3)).filter
    fun e => e.1.val + Plus.unitVec e.2 ∈ Plus.box r).image (bondAt N)

theorem vertexUnique (hN : 2*r+1 < N) : Function.Injective (vertexAt N (r:=r)) := by
  intro x y hy
  exact Plus.pos_inj hN 0 (Option.some.inj hy)

theorem bondUnique (hN : 2*r+1 < N) : Function.Injective (bondAt N (r:=r)) := by
  intro x y hy
  have w := Prod.mk.inj (Sum.inl.inj hy)
  exact Prod.ext (Plus.pos_inj hN 0 w.1) w.2

def restrictBox (r : ℕ) (σ : Spin (Vertex N)) : Plus.BoxConfig r :=
  fun x => σ (vertexAt N x)

theorem localEmbedded (σ : Spin (Vertex N)) (x : Plus.Site) (hx : x ∈ Plus.box r) :
    Plus.localSpin .free (restrictBox r σ) x = -sign (σ (some (Plus.pos 0 x))) := by
  rw [Plus.localSpin,dif_pos hx]
  exact ABF.s_eq (σ (some (Plus.pos 0 x)))

theorem localOutside (τ : Plus.BoxConfig r) (x : Plus.Site) (hx : x ∉ Plus.box r) :
    Plus.localSpin .free τ x = 0 := by
  rw [Plus.localSpin,dif_neg hx]

theorem localBack (τ : Plus.BoxConfig r) (x : Plus.Site) :
    (if x ∈ Plus.box r then (0:ℝ) else Plus.localSpin .free τ x) = 0 := by
  split
  · rfl
  · exact localOutside τ x (by assumption)

theorem edgeProduct (hK : 0 < K) (hh : 0 < h) (σ : Spin (Vertex N))
    (x : ↥(Plus.box r)) (i : Fin 3) :
    (if x.val + Plus.unitVec i ∈ Plus.box r then
      (graph N hK hh).J (bondAt N (x,i)) *
        pair ((graph N hK hh).l (bondAt N (x,i))) ((graph N hK hh).r (bondAt N (x,i))) σ
    else 0) =
    K * (Plus.localSpin .free (restrictBox r σ) x.val *
      Plus.localSpin .free (restrictBox r σ) (x.val + Plus.unitVec i)) := by
  split
  · rw [localEmbedded σ x.val x.property,localEmbedded σ _ (by assumption),neg_mul_neg]
    change K * (sign (σ (some (Plus.pos 0 x.val))) *
      sign (σ (some (Plus.pos 0 x.val + step N i)))) = _
    rw [Plus.pos_step]
  · rw [localOutside _ (x.val + Plus.unitVec i) (by assumption),mul_zero,mul_zero]

theorem insideWeight (hK : 0 < K) (hh : 0 < h) (hN : 2*r+1 < N)
    (σ : Spin (Vertex N)) :
    (graph N hK hh).factor (innerLinks N r) σ = Plus.weight K .free (restrictBox r σ) := by
  unfold Net.factor innerLinks Plus.weight
  congr 1
  rw [sum_image (bondUnique hN).injOn,sum_filter,Fintype.sum_prod_type]
  simp only [localBack,add_zero,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => edgeProduct hK hh σ x i

#print axioms vertexUnique
#print axioms bondUnique
#print axioms localEmbedded
#print axioms localOutside
#print axioms localBack
#print axioms edgeProduct
#print axioms insideWeight

end Rev229
