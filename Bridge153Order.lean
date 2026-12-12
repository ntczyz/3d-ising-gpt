import Bridge153Degree
open scoped BigOperators Matrix
open Finset Tile148 Pauli149 Mirror150
noncomputable section
namespace Bridge153
variable {I J : Type*}

def order (u : List I) (w : List J) : List (I ⊕ J) :=
  u.map Sum.inl ++ w.map Sum.inr

theorem order_length (u : List I) (w : List J) : (order u w).length=u.length+w.length := by
  simp [order]

theorem left_mem (u : List I) (w : List J) (i : I) : Sum.inl i ∈ order u w ↔ i ∈ u := by
  simp [order]

theorem right_mem (u : List I) (w : List J) (j : J) : Sum.inr j ∈ order u w ↔ j ∈ w := by
  simp [order]

theorem order_all {u : List I} {w : List J} (hu : ∀ i, i∈u) (hw : ∀ j, j∈w) (v : I ⊕ J) :
    v ∈ order u w := by
  cases v with
  | inl i => exact (left_mem ..).mpr (hu i)
  | inr j => exact (right_mem ..).mpr (hw j)

theorem left_nodup {u : List I} (hu : u.Nodup) :
    (u.map (Sum.inl : I → I ⊕ J)).Nodup :=
  hu.map (fun _ _ e => Sum.inl.inj e)

theorem right_nodup {w : List J} (hw : w.Nodup) :
    (w.map (Sum.inr : J → I ⊕ J)).Nodup :=
  hw.map (fun _ _ e => Sum.inr.inj e)

theorem order_nodup {u : List I} {w : List J} (hu : u.Nodup) (hw : w.Nodup) :
    (order u w).Nodup := by
  refine List.nodup_append.mpr ⟨left_nodup hu,right_nodup hw,?_⟩
  rw [List.disjoint_left]
  intro v hv hv'
  cases v <;> simp_all

theorem prefix_length (u : List I) : (u.map (Sum.inl : I → I ⊕ J)).length=u.length :=
  List.length_map ..

theorem prefix_eq (u : List I) (w : List J) :
    (order u w).take u.length = u.map Sum.inl := by
  simpa only [List.length_map,order] using
    List.take_left (u.map (Sum.inl : I → I ⊕ J)) (w.map Sum.inr)

theorem suffix_eq (u : List I) (w : List J) :
    (order u w).drop u.length = w.map Sum.inr := by
  simpa only [List.length_map,order] using
    List.drop_left (u.map (Sum.inl : I → I ⊕ J)) (w.map Sum.inr)

theorem extend_prefix (u : List I) (v w : List J) :
    order u (v++w) = order u v ++ w.map Sum.inr := by
  simp [order,List.append_assoc]

theorem prefix_nodup {u : List I} {v w : List J} (hu : u.Nodup) (hw : (v++w).Nodup) :
    (order u v).Nodup := order_nodup hu hw.of_append_left

theorem prefix_full {u : List I} {v w : List J} (hu : ∀ i, i∈u) (hw : ∀ j, j∈v++w)
    (y : I ⊕ J) : y ∈ order u v ++ w.map Sum.inr := by
  rw [←extend_prefix]
  exact order_all hu hw _

theorem prefix_aux {u : List I} {v w : List J} (hu : u.Nodup) (hw : (v++w).Nodup) :
    (order u v ++ w.map Sum.inr).Nodup := by
  rw [←extend_prefix]
  exact order_nodup hu hw

#print axioms order_all
#print axioms order_nodup
#print axioms prefix_eq
#print axioms suffix_eq
#print axioms prefix_aux
end Bridge153
