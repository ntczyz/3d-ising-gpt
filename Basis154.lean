import Seed154
import Channel154Free
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {H n : ℕ} {t : ℝ}

theorem vector_free (ht : 0<t) (lt : t<1) (E F : Finset (I×I)) (depth : n≤H+1) :
    Channel154.VectorFree (Channel154.attach t E (slab H F) (face H)) (fun _ => 1) n :=
  free_state ht lt E F depth

abbrev History (I : Type*) (H : ℕ) := Fin (H+1) → Config I

def history (t : ℝ) (H : ℕ) (E F : Finset (I×I)) :
    Matrix (Config (Site I H)) (History I H) ℝ :=
  fun i w => (Channel154.word (Channel154.attach t E (slab H F) (face H)) (H+1) w
    *ᵥ fun _ => 1) i

theorem cardinality (I : Type*) [Fintype I] [DecidableEq I] (H : ℕ) :
    Fintype.card (History I H)=Fintype.card (Config (Site I H)) := by
  simp only [History,Config,Site,Fintype.card_fun,Fintype.card_prod,←pow_mul]

theorem history_injective (ht : 0<t) (lt : t<1) (H : ℕ) (E F : Finset (I×I)) :
    Function.Injective (history t H E F).mulVecLin := by
  intro a b eq
  rw [mulVecLin_apply,mulVecLin_apply] at eq
  have z : history t H E F *ᵥ (a-b)=0 := by rw [mulVec_sub,eq,sub_self]
  have k : ∑ w, (a-b) w • (Channel154.word (Channel154.attach t E (slab H F) (face H))
      (H+1) w *ᵥ fun _ => (1:ℝ))=0 := by
    funext i
    rw [Finset.sum_apply]
    exact Eq.trans (sum_congr rfl (fun w _ => mul_comm _ _)) (congrFun z i)
  exact sub_eq_zero.mp (funext (free_state ht lt E F (le_refl (H+1)) (a-b) k))

theorem history_bijective (ht : 0<t) (lt : t<1) (H : ℕ) (E F : Finset (I×I)) :
    Function.Bijective (history t H E F).mulVecLin := by
  have e : FiniteDimensional.finrank ℝ (History I H → ℝ) =
      FiniteDimensional.finrank ℝ (Config (Site I H) → ℝ) := by
    rw [FiniteDimensional.finrank_pi,FiniteDimensional.finrank_pi,cardinality]
  have h := history_injective ht lt H E F
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp h⟩

def changeBasis (ht : 0<t) (lt : t<1) (H : ℕ) (E F : Finset (I×I)) :
    (History I H → ℝ) ≃ₗ[ℝ] (Config (Site I H) → ℝ) :=
  LinearEquiv.ofBijective _ (history_bijective ht lt H E F)

theorem unique_expansion (ht : 0<t) (lt : t<1) (H : ℕ) (E F : Finset (I×I))
    (v : Config (Site I H) → ℝ) :
    ∃! c, history t H E F *ᵥ c=v := by
  obtain ⟨hi,hs⟩ := history_bijective ht lt H E F
  obtain ⟨c,e⟩ := hs v
  exact ⟨c,e,fun _ w => hi (w.trans e.symm)⟩

#print axioms vector_free
#print axioms history_bijective
#print axioms unique_expansion
end Contact154
