import Weight220
set_option autoImplicit false
namespace Lattice220
open Filter Finset
open scoped Topology
variable {I : Type} [Fintype I]

theorem principal (t : ℝ) (p : 0<t) (q : t<1) (d : I→ℕ) (S : Finset (I→ℕ))
    (a : (I→ℕ)→ℝ) (c : I→ℝ) (x : ℕ→I→ℝ)
    (h : ∀i,Tendsto (fun n=>x n i/(t^n)^(d i)) atTop (𝓝 (c i)))
    (j : Set.InjOn (cost d) S) (non : S.Nonempty) :
    ∃u∈S, (∀z∈S,cost d u≤cost d z) ∧
      Tendsto (fun n=>evalP S a (x n)/(t^n)^(cost d u)) atTop (𝓝 (a u*mono c u)) := by
  classical
  obtain ⟨u,hu,least⟩ := S.exists_min_image (cost d) non
  refine ⟨u,hu,least,?_⟩
  let v := fun z=>a z*(if cost d z=cost d u then mono c z else 0)
  have s : (∑z∈S,v z)=a u*mono c u := by
    rw [sum_eq_single_of_mem u hu]
    · simp [v]
    · intro z hz diff
      have w : cost d z≠cost d u := fun e=>diff (j hz hu e)
      simp [v,w]
  rw [←s]
  have l : ∀z∈S,Tendsto (fun n=>a z*mono (x n) z/(t^n)^(cost d u)) atTop (𝓝 (v z)) := by
    intro z hz
    simpa only [v,mul_div_assoc] using
      (monoAsymptotic t p q d z x c h _ (least z hz)).const_mul (a z)
  simpa only [evalP,sum_div] using tendsto_finset_sum S l

theorem remainder_nonzero (y : ℕ→ℝ) (x : ℕ→ℝ) (a : ℝ) (p : a≠0)
    (h : Tendsto x atTop (𝓝 a)) (g : Tendsto (fun n=>y n-x n) atTop (𝓝 0)) :
    ¬∀ᶠn in atTop,y n=0 := by
  intro z
  have w : Tendsto y atTop (𝓝 a) := by simpa only [sub_add_cancel,zero_add] using g.add h
  have zz : y =ᶠ[atTop] (fun _=>0) := z
  exact p (tendsto_nhds_unique (w.congr' zz) tendsto_const_nhds)

#print axioms principal
#print axioms remainder_nonzero
end Lattice220
