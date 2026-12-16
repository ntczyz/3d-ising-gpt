import Limit204

namespace Rim204
open MovingPole148
noncomputable section
variable {R I J : Type*} [CommRing R]

def transport (u : I → Expr R J) : Expr R I → Expr R J
  | .con v => .con v
  | .var i => u i
  | .add p q => .add (transport u p) (transport u q)
  | .mul p q => .mul (transport u p) (transport u q)

theorem ev_transport (p : Expr R I) (u : I → Expr R J) (f : J → R) :
    ev f (transport u p) = ev (fun i => ev f (u i)) p := by
  induction p <;> simp_all only [ev,transport]

theorem bounded_transport {v : Temp186.Gauge R}
    (p : Temp186.Relation R I) (u : I → Temp186.Relation R J)
    (hp : Temp186.bounded v p) (hu : ∀ i, Temp186.bounded v (u i)) :
    Temp186.bounded v (transport u p) := by
  induction p with
  | con _ => exact hp
  | var i => exact hu i
  | add _ _ ih jh | mul _ _ ih jh => exact ⟨ih hp.1,jh hp.2⟩

abbrev Grid := ℕ × ℕ

theorem finite_extent (p : Expr R Grid) :
    ∃ N : ℕ, ∀ a b : Grid → R,
    (∀ i, i.1 < N → i.2 < N → a i = b i) → ev a p = ev b p := by
  induction p with
  | con _ => exact ⟨0,fun _ _ _ => rfl⟩
  | var i => exact ⟨i.1+i.2+1,fun _ _ h => h i (by omega) (by omega)⟩
  | add _ _ ih jh | mul _ _ ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    refine ⟨n+m,fun a b h => ?_⟩
    rw [ev,ev,hn a b (fun i i1 i2 => h i (by omega) (by omega)),
      hm a b (fun i i1 i2 => h i (by omega) (by omega))]

variable {F : Type*} [Field F] [CharZero F]
variable {f : Rows F} {B : ℕ → F}

def table (f : Rows F) (i : Grid) : Rows F := jet f i.1 i.2

/-- A polynomial expression over the entire grid only sees a finite rectangle. -/
theorem table_free (h : Band f B) (hn : NoRec B)
    (p : Temp186.Relation (Polynomial F) Grid)
    (hb : Temp186.bounded (gauge F) p) (live : ∃ w, ev w p ≠ 0) :
    ev (table f) p ≠ 0 := by
  obtain ⟨N,hN⟩ := finite_extent p
  let atN : Grid → Fin (N+1) × Fin (N+1) := fun i => (⟨i.1%(N+1),Nat.mod_lt _ (by omega)⟩,
    ⟨i.2%(N+1),Nat.mod_lt _ (by omega)⟩)
  let u := fun i => Expr.var (R := Rows F) (atN i)
  let box := fun (w : Grid → Rows F) (j : Fin (N+1) × Fin (N+1)) => w (j.1.val,j.2.val)
  have pull (w : Grid → Rows F) : ev (box w) (transport u p) = ev w p := by
    rw [ev_transport]
    apply hN
    intro i hi hj
    simp only [ev,u,box,atN,Nat.mod_eq_of_lt (show i.1 < N+1 by omega),
      Nat.mod_eq_of_lt (show i.2 < N+1 by omega)]
  obtain ⟨w,hw⟩ := live
  have witness : ev (box w) (transport u p) ≠ 0 := by rwa [pull]
  rw [←pull]
  exact independent h hn (transport u p) (bounded_transport p u hb (fun _ => trivial))
    ⟨_,witness⟩

#print axioms ev_transport
#print axioms bounded_transport
#print axioms finite_extent
#print axioms table_free
end
end Rim204
