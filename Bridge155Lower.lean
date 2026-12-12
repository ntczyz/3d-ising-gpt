import Bridge155Peel
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {D : X → ℝ} {V : Sq X} {n : ℕ}

def patch (d₀ : X) (q : Line X n × (X×Y)) : Line X (n+2) × Y :=
  (corn d₀ q.1 q.2.1,q.2.2)

theorem lower_pair (s a₀ b : X) (a : Line X n) (l : Y) (h : Halo X Y (n+3))
    (c : Line X (n+2) × Y → ℝ) :
    ∑ j, lower D V s h (corn a₀ a b,l) j * c j =
      ∑ d₀, V a₀ d₀ * ∑ y : Line X n, beam V a y * (side D V d₀ y *
        ∑ q : Line X n × (X×Y), lower D V d₀ (shell D V h) (y,(b,l)) q * c (patch d₀ q)) := by
  rw [Fintype.sum_prod_type,Flip155.corn_sum]
  simp only [lower,tri_peel,shell,patch,Fintype.sum_prod_type,mul_sum,sum_mul]
  apply sum_congr rfl
  intro d₀ _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro e _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro y _
  ring

theorem corn_split (a : Line X (n+2)) : ∃ (l : X) (x : Line X n) (r : X), corn l x r=a := by
  obtain ⟨⟨l,v⟩,hv⟩ := (split X (n+1)).surjective a
  obtain ⟨⟨u,r⟩,hu⟩ := (snocEquiv X n).surjective v
  subst a v
  exact ⟨l,u,r,rfl⟩

theorem lower_step (vf : Full V) (pd : ∀ x,D x≠0) (pv : ∀ x y,V x y≠0)
    (h : Halo X Y (n+3)) (next : Strong D V (shell D V h)) :
    Strong D V h := by
  intro s c zero j
  obtain ⟨d₀,d,e,eq⟩ := corn_split j.1
  let z := fun (a : Line X n) (b : X) (l : Y) (u : X) =>
    ∑ y, beam V a y * (side D V u y *
      ∑ q, lower D V u (shell D V h) (y,(b,l)) q * c (patch u q))
  have fixed (a : Line X n) (b : X) (l : Y) : z a b l d₀=0 := by
    apply vf (z a b l) _ d₀
    intro i
    exact (lower_pair s i b a l h c).symm.trans (zero _)
  have small (p : Line X n × (X×Y)) :
      ∑ q, lower D V d₀ (shell D V h) p q * c (patch d₀ q)=0 := by
    have pos : side D V d₀ p.1 ≠ 0 :=
      prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero (pd _) (pv _ _))
    apply (mul_eq_zero.mp _).resolve_left pos
    exact beam_full vf n (fun y => side D V d₀ y *
      ∑ q, lower D V d₀ (shell D V h) (y,p.2) q * c (patch d₀ q))
      (fun a => fixed a p.2.1 p.2.2) p.1
  have fin := next d₀ (fun q => c (patch d₀ q)) small (d,e,j.2)
  simpa only [patch,eq] using fin

theorem lower_zero (h : Halo X Y 1) (f : ∀ s, Full (fun i j => h i j (fun _ => s))) :
    Strong D V h := by
  intro s c zero j
  let x : Line X 0 := fun i => i.elim0
  have e (p : Line X 0) : p=x := Subsingleton.elim _ _
  have b (i : Y) : (∑ k,h i k (fun _ => s)*c (x,k))=0 := by
    have z := zero (x,i)
    rw [Fintype.sum_prod_type,sum_eq_single_of_mem x (mem_univ _)] at z
    · exact z
    · intro v _ ne
      exact False.elim (ne (e v))
  have g := f s (fun k => c (x,k)) b j.2
  simpa only [←e j.1] using g

theorem lower_one (h : Halo X Y 2)
    (f : Full (fun p q : X×Y => V p.1 q.1 *
      h p.2 q.2 (corn p.1 (fun i : Fin 0 => i.elim0) q.1))) : Strong D V h := by
  intro s c zero j
  let g := fun p : X×Y => c (fun _ => p.1,p.2)
  have line (u : Line X 1) : (fun _ : Fin 1 => u 0)=u :=
    funext fun i => congrArg u (Subsingleton.elim _ _)
  have b (p : X×Y) :
      ∑ q : X×Y, V p.1 q.1 * h p.2 q.2
        (corn p.1 (fun i : Fin 0 => i.elim0) q.1) * g q = 0 := by
    have z := zero (fun _ => p.1,p.2)
    rw [Fintype.sum_prod_type,line_sum] at z
    rw [Fintype.sum_prod_type]
    simpa [g,lower,tri_one,show ∀ (x : X) (l : Line X 0),
      (Fin.cons x l : Line X 1)=(fun _ => x) from fun x l => by
      simpa using (line (Fin.cons x l)).symm] using z
  have v := f g b (j.1 0,j.2)
  simpa only [g,line] using v

#print axioms lower_pair
#print axioms lower_step
#print axioms lower_zero
#print axioms lower_one
end Bridge155
