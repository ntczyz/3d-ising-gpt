import Gate165Network
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Coarse169

abbrev Gauge (C : Type) := State C × State C
variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
variable (a b : V → C)

def act (q : State V) (h : Gauge C) : State V :=
  fun v => xor (q v) (xor (h.1 (a v)) (h.2 (b v)))
def add (h k : Gauge C) : Gauge C := (xorState h.1 k.1,xorState h.2 k.2)
def neutral (a b : V → C) := univ.filter (fun h : Gauge C => ∀ v,h.1 (a v)=h.2 (b v))
def orbit (q : State V) := univ.image (act a b q)
def classes (a b : V → C) := univ.image (orbit a b)
def rep (a b : V → C) (s : Finset (State V)) :=
  if h : ∃ q,orbit a b q=s then Classical.choose h else nilState V

theorem compose (q : State V) (h k : Gauge C) :
    act a b (act a b q h) k=act a b q (add h k) := by
  funext v
  simp only [act,add,xorState]
  cases q v <;> cases h.1 (a v) <;> cases h.2 (b v) <;>
    cases k.1 (a v) <;> cases k.2 (b v) <;> rfl

theorem cancel (h k : Gauge C) : add h (add h k)=k := by
  apply Prod.ext
  · funext i
    simp only [add,xorState]
    cases h.1 i <;> cases k.1 i <;> rfl
  · funext i
    simp only [add,xorState]
    cases h.2 i <;> cases k.2 i <;> rfl

theorem same_orbit (q : State V) (h : Gauge C) :
    orbit a b (act a b q h)=orbit a b q := by
  ext x
  simp only [orbit,mem_image,mem_univ,true_and,compose]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨add h k,e⟩
  · rintro ⟨k,e⟩
    exact ⟨add h k,by rw [cancel,e]⟩

theorem fixed (q : State V) (k : Gauge C) :
    act a b q k=q ↔ k∈neutral a b := by
  have e : act a b q k=q ↔ ∀ v,act a b q k v=q v := ⟨congrFun,funext⟩
  simp only [e,neutral,mem_filter,mem_univ,true_and]
  refine forall_congr' (fun v => ?_)
  simp only [act]
  cases q v <;> cases k.1 (a v) <;> cases k.2 (b v) <;> decide

theorem multiplicity (q : State V) (h : Gauge C) :
    (univ.filter (fun k => act a b q k=act a b q h)).card=(neutral a b).card := by
  apply card_bij' (fun k _ => add h k) (fun k _ => add h k)
  · intro k hk
    rw [←fixed a b (act a b q h),compose,cancel]
    exact (mem_filter.mp hk).2
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,by rw [←compose]; exact (fixed a b _ _).mpr hk⟩
  all_goals intros; exact cancel _ _

theorem orbit_sum (q : State V) (f : State V → ℝ) :
    (∑ h,f (act a b q h)) = ((neutral a b).card:ℝ)*∑ x ∈ orbit a b q,f x := by
  have g : ∀ h ∈ univ,act a b q h ∈ orbit a b q := fun h u => mem_image.mpr ⟨h,u,rfl⟩
  rw [←sum_fiberwise_of_maps_to g,mul_sum]
  apply sum_congr rfl
  intro x hx
  obtain ⟨h,_,rfl⟩ := mem_image.mp hx
  rw [sum_congr rfl (g:=fun _ => f (act a b q h)) (fun k u =>
    congrArg f (mem_filter.mp u).2),sum_const,nsmul_eq_mul,multiplicity]

theorem regroup (f : State V → ℝ) :
    ((neutral a b).card:ℝ) * ∑ x,f x =
      ∑ s ∈ classes a b,∑ h,f (act a b (rep a b s) h) := by
  have w : ∀ x ∈ univ,orbit a b x ∈ classes a b := fun x u => mem_image.mpr ⟨x,u,rfl⟩
  rw [←sum_fiberwise_of_maps_to w,mul_sum]
  apply sum_congr rfl
  intro s hs
  obtain ⟨q,_,rfl⟩ := mem_image.mp hs
  have p : ∃ z,orbit a b z=orbit a b q := ⟨q,rfl⟩
  rw [orbit_sum,rep,dif_pos p,Classical.choose_spec p]
  congr 2
  ext x
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    rw [←h]
    refine mem_image.mpr ⟨(nilState C,nilState C),mem_univ _,?_⟩
    funext v
    simp [act,nilState]
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact same_orbit a b q k

#print axioms multiplicity
#print axioms orbit_sum
#print axioms regroup
end Coarse169
