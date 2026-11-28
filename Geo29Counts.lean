import Geo29Buckets
namespace Geo29
open Face
def wallList (R : ℕ) (f : Face) := aux R f :: walls R f
theorem wall_count (R : ℕ) (f : Face) : (wallList R f).length=28 := by cases f <;> rfl
theorem nearest_list (R f p) : nearest R f p ∈ wallList R f :=
  List.mem_cons.mpr (choose_spec p (aux R f) (walls R f)).1
noncomputable def join {α β : Type*} (F : α → Finset β) : List α → Finset β
  | [] => ∅
  | w::ws => by classical exact F w ∪ join F ws
theorem join_mem {α β : Type*} (l : List α) (F : α → Finset β) (w : α) (p : β)
    (hw : w∈l) (hp : p∈F w) : p∈join F l := by
  classical
  induction l with
  | nil => simp at hw
  | cons a l ih =>
    rcases List.mem_cons.mp hw with e|e
    · subst a; exact Finset.mem_union_left _ hp
    · exact Finset.mem_union_right _ (ih e)
theorem join_bound {α β : Type*} (l : List α) (F : α → Finset β) (A : ℕ)
    (h : ∀ w, (F w).card≤A) : (join F l).card ≤ l.length*A := by
  classical
  induction l with
  | nil => simp [join]
  | cons a l ih =>
    have ha:=h a
    have u:=Finset.card_union_le (F a) (join F l)
    simp only [join,List.length_cons,Nat.succ_mul]
    omega
noncomputable def band (c R f d k) := join (fun w =>
  packed c R f d (w,true,k) ∪ packed c R f d (w,false,k)) (wallList R f)
theorem band_card (c R f d k) (hr : 1≤R) : (band c R f d k).card ≤ 2744000*R*(k+1)^2 := by
  have bound (w : Wall) : (packed c R f d (w,true,k) ∪ packed c R f d (w,false,k)).card≤
      2*(49*1000*R*(k+1)^2) := by
    have h := Finset.card_union_le (packed c R f d (w,true,k)) (packed c R f d (w,false,k))
    linarith [packed_card c R f d w true k hr, packed_card c R f d w false k hr]
  have h:=join_bound (wallList R f) _ _ bound
  rw [wall_count] at h
  unfold band
  convert h using 1; ring
noncomputable def rimPart (c R f d w) := (owned c R f d).filter (fun p =>
  nearest R f p=w ∧ depth R f p=0)
noncomputable def rim (c R f d) := join (rimPart c R f d) (wallList R f)
theorem rim_part_bound (c R f d w) (hr : 1≤R) : (rimPart c R f d w).card≤49000*R := by
  classical
  by_cases h : (rimPart c R f d w).Nonempty
  · obtain ⟨v,hv⟩:=h
    have ne:= nonparallel R f v
    have hvw:= (Finset.mem_filter.mp hv).2.1
    rw [hvw] at ne
    have sub : rimPart c R f d w ⊆ stripe c R f d w.1 (w.2-2000) 0 1000 := by
      intro p hp
      obtain ⟨ho,he,hz⟩:=Finset.mem_filter.mp hp
      simp only [depth,he,dist] at hz
      apply Finset.mem_filter.mpr
      refine ⟨ho,?_⟩
      norm_num
      omega
    have h' := (Finset.card_le_card sub).trans (stripe_card _ _ _ _ _ _ _ _ hr ne.symm)
    simpa using h'
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
theorem rim_card (c R f d) (hr : 1≤R) : (rim c R f d).card≤1372000*R := by
  have h:=join_bound (wallList R f) _ _ (fun w => rim_part_bound c R f d w hr)
  rw [wall_count] at h
  unfold rim
  convert h using 1; ring
theorem bins_cover (c R f d p) (hr : 1≤R) (h : p∈owned c R f d) :
    p∈rim c R f d ∨ ∃ k<index R, p∈band c R f d k := by
  classical
  let w := nearest R f p
  have hw : w∈wallList R f := nearest_list _ _ _
  by_cases z : depth R f p=0
  · exact Or.inl (join_mem _ _ _ _ hw (Finset.mem_filter.mpr ⟨h,rfl,z⟩))
  · right
    let j := index (depth R f p)
    have posj : 0<j := by
      by_contra hn
      have he : index (depth R f p)=0 := by change j=0; omega
      have hu:=(index_bounds (depth R f p)).2
      rw [he] at hu; simp at hu; omega
    have hD:=cap_depth_small R f p (mother_in_box _ _ _ hr ((mem_owned _ _ _ _ _ hr).mp h).1)
    have small : j≤index R := by
      by_contra hn
      have pow:=Nat.pow_le_pow_left (show index R+1≤j by omega) 3
      have h1:= (index_bounds R).2
      have h2 : j^3≤depth R f p := (index_bounds _).1
      omega
    refine ⟨j-1,by omega,join_mem _ _ _ _ hw ?_⟩
    by_cases sg : w.2≤ell w.1 p
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      exact ⟨h,by omega,by simp [tag,w,j] at sg ⊢; exact sg⟩
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨h,by omega,by simp [tag,w,j] at sg ⊢; exact sg⟩
theorem bin_count_real (R : ℕ) (v : ℝ) (hv : 1≤v) (hR : (R:ℝ)≤v^3) :
    (index R:ℝ) ≤ v := by
  by_contra hn
  have ht := pow_lt_pow_left (lt_of_not_ge hn) (by linarith : 0≤v) (by decide : (3:ℕ)≠0)
  have lo : (index R:ℝ)^3≤R := by exact_mod_cast (index_bounds R).1
  linarith
end Geo29
