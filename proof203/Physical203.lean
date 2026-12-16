import Translate203
import Thermal198
import GibbsCap28
namespace Physical203
open GraphSources105 Ferro198 Lock203 Translate203 Finset
open scoped BigOperators
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V]

def en (E : Finset J) (p : J → Source V) (σ : V → Bool) :=
  ∑ e ∈ E,chi (p e) σ

theorem from_base (E : Finset J) (p : J → Source V) (a : Source V) (K : ℝ) :
    mean (base E p K) a =
    GibbsCap28.avg (fun _ => 1) (en E p) (chi a) K := by
  have v := measured E p K (∅ : Finset Unit) (fun _ => a) 0 a
  have emp : insertAll (base E p K) (∅ : Finset Unit) (fun _ => a) (Real.tanh 0) =
      base E p K := by funext σ;simp [insertAll]
  rw [emp] at v
  rw [←v]
  simp only [mean,mass,mom,thermal,GibbsCap28.avg,GibbsCap28.mass,en,zero_mul,
    add_zero,one_mul]

/-- The source at an original edge may be zero after contraction.
That constant energy term contributes zero to the response. -/
theorem dmean (E : Finset J) (p : J → Source V) (a : Source V) (K : ℝ) :
    HasDerivAt (fun s => mean (base E p s) a)
      (∑ e ∈ E,cov (base E p K) a (p e)) K := by
  have d := GibbsCap28.davg (fun _ => 1) (en E p) (chi a) (by intro;norm_num) K
  have split := GibbsCap28.cov_sum (fun _ => 1) (en E p) (chi a)
    E (fun e => chi (p e)) K
  change GibbsCap28.cov _ _ _ (en E p) _ = _ at split
  rw [split] at d
  have eq (e : J) : (fun σ => chi a σ*chi (p e) σ)=chi (a+p e) := by
    funext σ
    rw [chi_add]
  simp only [GibbsCap28.cov,eq] at d
  simp only [cov,from_base]
  exact d

theorem physical_shift (E : Finset J) (p : J → Source V) (a : Source V)
    (K D v : ℝ) :
    HasDerivAt (fun x => mean (base E p (K-D*x)) a)
      (-D*∑ e ∈ E,cov (base E p (K-D*v)) a (p e)) v := by
  have h := (hasDerivAt_const v K).sub ((hasDerivAt_id' v).const_mul D)
  have r := (dmean E p a (K-D*v)).comp v h
  simpa only [Function.comp_def,mul_one,zero_sub,mul_comm] using r

variable {I : Type*} [Fintype I] [DecidableEq I] [AddGroup I]
theorem move_gain (p : Edge I → Source V) (K : ℝ) (hk : 0<K)
    (a : Source V) (L : List (Edge I)) (i : I) :
    let w := base univ p K
    let v := lock w ((L.map (move i)).map p)
    0≤mean v a-mean w a ∧
    mean v a-mean w a ≤ price (Real.tanh K) (fun e => cov w a (p e)) (L.map (move i)) := by
  obtain ⟨ht,lt⟩ := tanh_bounds hk.le
  have hw : Ferro (base univ p K) := ferro_grows Ferro.init (add_all _ _ _ _ ht lt)
  have c (q) (hq : q ∈ (L.map (move i)).map p) : CanCut (base univ p K) (Real.tanh K) q := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
    exact can_all _ Ferro.init univ p _ ht lt e (mem_univ e)
  obtain ⟨pos,lim⟩ := gain_all (tanh_positive hk) lt hw a _ c
  rw [price_image _ _ p] at lim
  exact ⟨pos,(le_mul_of_one_le_left pos (by linarith : 1≤1+Real.tanh K)).trans lim⟩

#print axioms from_base
#print axioms dmean
#print axioms physical_shift
#print axioms move_gain
end
end Physical203
