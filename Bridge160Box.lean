import Bridge160
namespace Bridge160
variable {I J : Type*}

def append (u : I → Bool) (v : J → Bool) : I ⊕ J → Bool := Sum.elim u v

theorem One.left {u u' : I → Bool} (h : One u u') (v : J → Bool) :
    One (append u v) (append u' v) := by
  obtain ⟨k,ne,eq⟩ := h
  refine ⟨Sum.inl k,ne,?_⟩
  rintro (j|j) q
  · exact eq j (fun e => q (congrArg Sum.inl e))
  · rfl

theorem One.right (u : I → Bool) {v v' : J → Bool} (h : One v v') :
    One (append u v) (append u v') := by
  obtain ⟨k,ne,eq⟩ := h
  refine ⟨Sum.inr k,ne,?_⟩
  rintro (j|j) q
  · rfl
  · exact eq j (fun e => q (congrArg Sum.inr e))

abbrev Box (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev Digits (p q r : ℕ) := Fin p ⊕ Fin q ⊕ Fin r
variable {a b c p q r : ℕ}

/-- Each coordinate uses its own Gray segment. Unused vertices and cube
edges not arising from physical edges need not be coupled. -/
def encode (p q r : ℕ) (x : Box a b c) : Digits p q r → Bool :=
  append (gray p x.1.val) (append (gray q x.2.1.val) (gray r x.2.2.val))

theorem box_inj (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) :
    Function.Injective (encode (a:=a) (b:=b) (c:=c) p q r) := by
  intro x y e
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · exact gray_inj (x.1.isLt.trans_le ha) (y.1.isLt.trans_le ha)
      (funext fun i => congrFun e (Sum.inl i))
  · exact gray_inj (x.2.1.isLt.trans_le hb) (y.2.1.isLt.trans_le hb)
      (funext fun i => congrFun e (Sum.inr (Sum.inl i)))
  · exact gray_inj (x.2.2.isLt.trans_le hc) (y.2.2.isLt.trans_le hc)
      (funext fun i => congrFun e (Sum.inr (Sum.inr i)))

def forward (x y : Box a b c) : Prop :=
  (x.1.val+1=y.1.val ∧ x.2=y.2) ∨
  (x.2.1.val+1=y.2.1.val ∧ x.1=y.1 ∧ x.2.2=y.2.2) ∨
  (x.2.2.val+1=y.2.2.val ∧ x.1=y.1 ∧ x.2.1=y.2.1)

theorem forward_one (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r)
    {x y : Box a b c} (e : forward x y) :
    One (encode p q r x) (encode p q r y) := by
  unfold encode
  rcases e with ⟨g,h⟩|⟨g,h,k⟩|⟨g,h,k⟩
  · rw [h,←g]
    exact (gray_step (g.symm ▸ y.1.isLt.trans_le ha)).left _
  · rw [h,k,←g]
    exact One.right _ ((gray_step (g.symm ▸ y.2.1.isLt.trans_le hb)).left _)
  · rw [h,k,←g]
    exact One.right _ (One.right _ (gray_step (g.symm ▸ y.2.2.isLt.trans_le hc)))

theorem box_edge (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r)
    {x y : Box a b c} (e : forward x y ∨ forward y x) :
    One (encode p q r x) (encode p q r y) :=
  e.elim (forward_one ha hb hc) (fun h => (forward_one ha hb hc h).symm)

theorem cover (a b c : ℕ) :
    ∃ p q r, Function.Injective (encode (a:=a) (b:=b) (c:=c) p q r) ∧
      ∀ x y : Box a b c, forward x y ∨ forward y x →
        One (encode p q r x) (encode p q r y) := by
  have h (m : ℕ) : m≤2^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have z : 0 < (2:ℕ)^m := by positivity
      rw [pow_succ]
      omega
  exact ⟨a,b,c,box_inj (h a) (h b) (h c),fun _ _ => box_edge (h a) (h b) (h c)⟩

#print axioms box_inj
#print axioms box_edge
#print axioms cover
end Bridge160
