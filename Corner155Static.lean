import Corner155Mixed
open Finset Mirror150 Bridge155 Tile148 Pauli149 Contact154 Channel154
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] {t α : ℝ} {H : ℕ}
local notation "U" => Config I
local notation "J" => Config (Site I H)

def combine (h : Line U (H+2) → ℝ) (a : U → ℝ) : J → ℝ :=
  ∑ i,a i • readEnd h i

theorem evaluate {F : Finset (I×I)} {h : Line U (H+2) → ℝ}
    (p : Words155.PF (plane t F) (V t) (H+2) h α) (a : U → ℝ) (n : ℕ) :
    Mixed.End.read (V t) (Channel154.attach t F (slab H F) (face H)) (readEnd h) a n =
      (rate I H α)^n • combine h a := by
  rw [Mixed.End.read,combine,Finset.smul_sum]
  exact sum_congr rfl (fun i _ => by rw [state_pow (main_eigen p),smul_comm]; rfl)

theorem static_lower (ht : 0<t) (lt : t<1) (F : Finset (I×I))
    {h : Line U (H+2) → ℝ} (p : Words155.PF (plane t F) (V t) (H+2) h α)
    (P : Y → U → ℝ) (a : U → ℝ) (pos : ∀ i,0≤a i) (nz : a≠0)
    (c : Y → List U → ℝ) :
    let A := Channel154.attach t F (slab H F) (face H)
    combine h a = (∑ s,∑ d ∈ range H,Channel154.poly A (c s) (d+1) *ᵥ
      combine h (P s)) →
      2^Fintype.card I ≤ 2*Fintype.card Y := by
  intro A eq
  by_contra! small
  have sz : 2*Fintype.card Y < Fintype.card (Config I) := by
    simpa only [Config,Fintype.card_fun,Fintype.card_bool] using small
  let β := rate I H α
  let q := fun y w => β^List.length w * c y w
  apply Mixed.End.target (P:=P) sz (principal_basis ht lt F p) ht lt pos nz
  refine ⟨q,?_⟩
  rw [Mixed.End.syst,evaluate p,eq,Finset.smul_sum]
  apply sum_congr rfl
  intro s _
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro d hd
  have k : d<H := mem_range.mp hd
  have pol : poly A (q s) (d+1)=β^(d+1) • poly A (c s) (d+1) := by
    simp only [poly,Finset.smul_sum,q,List.length_ofFn,smul_smul]
  rw [evaluate p,pol,scale_action,Matrix.mulVec_smul,smul_smul,←pow_add,
    show d+1+(H-d)=H+1 from by omega]

#print axioms evaluate
#print axioms static_lower
end Corner155
