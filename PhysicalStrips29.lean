import Geo29Counts
namespace Geo29
abbrev Kind := Cell × Face × Dir
def kinds : List Kind := [Cell.oct,.pos,.neg].bind fun c =>
  [Face.mm,.mp,.pm,.pp].bind fun f => [Dir.x,.y,.z].map fun d => (c,f,d)
theorem kind_mem (q : Kind) : q ∈ kinds := by
  obtain ⟨c,f,d⟩ := q
  cases c <;> cases f <;> cases d <;> decide
noncomputable def tagged (F : Kind → Finset P) (q : Kind) :=
  (F q).image (fun p => (q,p))
noncomputable def gather (F : Kind → Finset P) := join (tagged F) kinds
theorem gathered {F : Kind → Finset P} (q : Kind) (p : P) (hp : p ∈ F q) :
    (q,p) ∈ gather F := by
  apply join_mem _ _ q _ (kind_mem q)
  exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
theorem gather_bound (F : Kind → Finset P) (M : ℕ) (h : ∀ q, (F q).card ≤ M) :
    (gather F).card ≤ 36*M := by
  exact join_bound kinds _ _ (fun q => Finset.card_image_le.trans (h q))
noncomputable def allBand (R k : ℕ) := gather (fun q => band q.1 R q.2.1 q.2.2 k)
noncomputable def allRim (R : ℕ) := gather (fun q => rim q.1 R q.2.1 q.2.2)
theorem physical_band_card (R k : ℕ) (hr : 1≤R) :
    (allBand R k).card ≤ 98784000*R*(k+1)^2 := by
  have h := gather_bound _ _ (fun q => band_card q.1 R q.2.1 q.2.2 k hr)
  convert h using 1; ring
theorem physical_rim_card (R : ℕ) (hr : 1≤R) :
    (allRim R).card ≤ 49392000*R := by
  have h := gather_bound _ _ (fun q => rim_card q.1 R q.2.1 q.2.2 hr)
  convert h using 1; ring
theorem physical_cover (q : Kind) (R : ℕ) (p : P) (hr : 1≤R)
    (h : p ∈ owned q.1 R q.2.1 q.2.2) :
    (q,p) ∈ allRim R ∨ ∃ k<index R, (q,p) ∈ allBand R k := by
  rcases bins_cover _ _ _ _ _ hr h with a | ⟨k,hk,a⟩
  · exact Or.inl (gathered (F := fun j => rim j.1 R j.2.1 j.2.2) q p a)
  · exact Or.inr ⟨k,hk,gathered (F := fun j => band j.1 R j.2.1 j.2.2 k) q p a⟩
theorem join_witness {α β : Type*} (l : List α) (F : α → Finset β) (p : β)
    (h : p ∈ join F l) : ∃ a ∈ l, p ∈ F a := by
  classical
  induction l with
  | nil => simp [join] at h
  | cons a l ih =>
    rcases Finset.mem_union.mp h with ha | hl
    · exact ⟨a,List.mem_cons_self _ _,ha⟩
    · obtain ⟨b,hb,hp⟩ := ih hl
      exact ⟨b,List.mem_cons_of_mem _ hb,hp⟩
theorem physical_depth (q : Kind) (R k : ℕ) (p : P) (h : (q,p) ∈ allBand R k) :
    (k+1)^3 ≤ depth R q.2.1 p := by
  classical
  obtain ⟨q',_,hq⟩ := join_witness _ _ _ h
  obtain ⟨p',hp,he⟩ := Finset.mem_image.mp hq
  cases he
  obtain ⟨w,_,hw⟩ := join_witness _ _ _ hp
  have aux (s : Bool) (hs : p ∈ packed q.1 R q.2.1 q.2.2 (w,s,k)) :
      (k+1)^3 ≤ depth R q.2.1 p := by
    obtain ⟨_,hd,ht⟩ := Finset.mem_filter.mp hs
    have eq : index (depth R q.2.1 p)-1=k := congrArg (fun a : Wall × Bool × ℕ => a.2.2) ht
    have ⟨lo,hi⟩ := index_bounds (depth R q.2.1 p)
    have nz : index (depth R q.2.1 p) ≠ 0 := by
      intro hz
      rw [hz] at hi
      simp at hi
      omega
    rwa [show k+1=index (depth R q.2.1 p) by omega]
  exact (Finset.mem_union.mp hw).elim (aux true) (aux false)
-- Uniform lattice window: even the endpoints of unit bonds can be included
-- as long as their coordinates lie in this box about the owned tail.
def window (p u : P) (s : ℤ) := |u.1-p.1| ≤ s ∧ |u.2.1-p.2.1| ≤ s ∧ |u.2.2-p.2.2| ≤ s
theorem window_variation (p u : P) (g : Face) (s : ℤ) (h : window p u s) :
    |ell g u-ell g p| ≤ 3*s := by
  rcases h with ⟨hx,hy,hz⟩
  rw [abs_le] at hx hy hz ⊢
  cases g <;> simp [ell,sx,sy,OctaBins28.layer] <;> omega
theorem physical_window (q : Kind) (R k : ℕ) (p u : P) (w : Wall)
    (hb : (q,p) ∈ allBand R k) (hw : w∈walls R q.2.1)
    (hu : window p u (300*((k+1:ℕ)^3:ℕ))) :
    (w.2 ≤ ell w.1 u ↔ w.2 ≤ ell w.1 p) := by
  have hh := (Nat.mul_le_mul_left 1000 (physical_depth q R k p hb)).trans
    (depth_all_walls R q.2.1 p w hw)
  change 1000*(k+1)^3 ≤ (ell w.1 p-w.2).natAbs at hh
  have hd : (1000:ℤ)*(((k+1)^3:ℕ):ℤ) ≤ |ell w.1 p-w.2| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh
  have hv := abs_le.mp (window_variation p u w.1 _ hu)
  have hpos : (0:ℤ)<(((k+1)^3:ℕ):ℤ) := by positivity
  rcases le_total 0 (ell w.1 p-w.2) with a|a
  · rw [abs_of_nonneg a] at hd
    omega
  · rw [abs_of_nonpos a] at hd
    omega
end Geo29



