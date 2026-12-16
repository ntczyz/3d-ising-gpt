import Lock203
namespace Lock203
open Ferro198 GraphSources105
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {w : Weight V} {t : ℝ} {b : Source V}

theorem lower (hw : Ferro w) (ht : 0<t) (lt : t<1) (hb : CanCut w t b) :
    t ≤ mean w b := by
  obtain ⟨d,hd,eq⟩ := hb
  have e : mom d (b+b)=Z d := by
    simp only [mom,chi_add,chi_sq,one_mul,mass]
  rw [mean,le_div_iff (zpos hw),eq,
    show Z (bond d t b)=Z d + t*mom d b by simp only [Z,mstep,zero_add],mstep,e]
  linarith only [mul_nonneg (show 0≤1-t^2 by nlinarith) (positive hd b)]

theorem sharp (hw : Ferro w) (ht : 0<t) (lt : t<1) (hb : CanCut w t b) (p a : Source V) :
    cov w p (a+b) ≤ mean w a*cov w p b+t⁻¹*cov w p a := by
  obtain ⟨d,hd,eq⟩ := hb
  have ag : Grows d w := eq.symm ▸ Grows.more Grows.refl b t ht.le lt
  apply le_of_mul_le_mul_left _ ht
  have h := mul_le_mul_of_nonneg_right (grows hd ag a) (gks hw p b)
  have z := mul_nonneg (show 0≤1-t*mean w b by
    linarith [mul_le_mul_of_nonneg_left (interval hw b).2 ht.le]) (gks hd p a)
  rw [exact_cut (zpos hw) hd eq,mul_add,←mul_assoc t t⁻¹,mul_inv_cancel ht.ne',one_mul]
  linarith only [z,mul_le_mul_of_nonneg_left h ht.le]

theorem dstep (ht : 0<t) (lt : t<1) (h : Ferro w)
    (hb : CanCut w t b) (L : List (Source V)) :
    (1+t)*gsum L (mean w) ≤ gsum (b::L) (mean w) := by
  rw [gsum,←gsum_mul]
  apply gsum_mono
  intro q
  have c := gks h q b
  rw [cov] at c
  linarith only [c,mul_le_mul_of_nonneg_left (lower h ht lt hb) (interval h q).1]

theorem block_cost (ht : 0<t) (lt : t<1) (h : Ferro w) (p : Source V)
    (L : List (Source V)) (cuttable : ∀ q ∈ L,CanCut w t q) :
    (1+t)*gsum L (cov w p) ≤ gsum L (mean w)*price t (cov w p) L := by
  induction L with
  | nil =>
    have e : mean w 0=1 := div_self (zpos h).ne'
    simp [gsum,cov,e,price]
  | cons b L ih =>
    have hb := cuttable b (by simp)
    have step := ih (fun q hq => cuttable q (by simp [hq]))
    have up : gsum (b::L) (cov w p) ≤
        cov w p b*gsum L (mean w)+(1+t⁻¹)*gsum L (cov w p) := by
      rw [gsum,←gsum_mul,←gsum_mul,←gsum_add]
      apply gsum_mono
      intro q
      linarith only [sharp h ht lt hb p q]
    have c := gsum_nonneg L (fun q => gks h p q)
    have ep := le_trans (mul_nonneg (by positivity) c) step
    have pos : 0<gsum L (mean w) := lt_of_lt_of_le (by norm_num) (den_lower h L)
    have v := nonneg_of_mul_nonneg_right ep pos
    have r := dstep ht lt h hb L
    have bound : gsum (b::L) (cov w p) ≤ gsum L (mean w)*price t (cov w p) (b::L) := by
      have e : 1+t⁻¹=t⁻¹*(1+t) := by rw [mul_add,inv_mul_cancel ht.ne'];ring
      rw [price]
      rw [e] at up
      linarith only [up,mul_le_mul_of_nonneg_left step (inv_nonneg.mpr ht.le)]
    have pn : 0≤price t (cov w p) (b::L) := by
      rw [price]
      exact add_nonneg (gks h p b) (mul_nonneg (inv_nonneg.mpr ht.le) v)
    exact (mul_le_mul_of_nonneg_left bound (by positivity : 0≤1+t)).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right r pn)

theorem gain_all (ht : 0<t) (lt : t<1) (h : Ferro w) (p : Source V)
    (L : List (Source V)) (cuttable : ∀ q ∈ L,CanCut w t q) :
    0 ≤ mean (lock w L) p - mean w p ∧
    (1+t)*(mean (lock w L) p-mean w p) ≤ price t (cov w p) L := by
  have pos : 0<gsum L (mean w) := lt_of_lt_of_le (by norm_num) (den_lower h L)
  rw [exact_ratio h]
  refine ⟨div_nonneg (gsum_nonneg L (fun q => gks h p q)) pos.le,?_⟩
  rw [←mul_div_assoc,div_le_iff pos,mul_comm (price _ _ _)]
  exact block_cost ht lt h p L cuttable

#print axioms lower
#print axioms sharp
#print axioms dstep
#print axioms block_cost
#print axioms gain_all
end
end Lock203
