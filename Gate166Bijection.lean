import Vacuum166Rep
open Gate165 Vacuum166
namespace Grid166

def move (s : State Port) (b : Bool) (x : State Port) :=
  if b then xorState x s else x

def code (r : (Bool × Port) × Bool × Bool × Bool × Bool) :=
  move fx r.2.2.2.2 (move fy r.2.2.2.1 (move fz r.2.2.1 (move all r.2.1 (rep r.1.1 r.1.2))))

def quad (a b c d : Bool) := xor (xor a b) (xor c d)

def syndrome (x : State Port) :=
  (quad (x 0) (x 1) (x 2) (x 3), quad (x 1) (x 2) (x 5) (x 6),
   quad (x 2) (x 3) (x 4) (x 5), quad (x 4) (x 5) (x 6) (x 7))

theorem swap_xor (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem quad_xor (a b c d u v w z : Bool) :
    quad (xor a u) (xor b v) (xor c w) (xor d z) = xor (quad a b c d) (quad u v w z) := by
  unfold quad
  rw [swap_xor a u b v,swap_xor c w d z,swap_xor (xor a b) (xor u v) (xor c d) (xor w z)]

theorem stable {s : State Port} (h : syndrome s=(false,false,false,false))
    (b : Bool) (x : State Port) : syndrome (move s b x)=syndrome x := by
  cases b
  · rfl
  · simp only [syndrome,Prod.mk.injEq] at h
    simp only [move,if_true,syndrome,xorState,quad_xor,h.1,h.2.1,h.2.2.1,h.2.2.2]
    simp

theorem rep_value : ∀ (b : Bool) (j : Port),
    syndrome (rep b j)=(xor b (fz j),fx j,fy j,fz j) := by decide

theorem port_unique : ∀ (i j : Port),fx i=fx j → fy i=fy j → fz i=fz j → i=j := by decide

theorem code_value (r : (Bool × Port) × Bool × Bool × Bool × Bool) :
    syndrome (code r)=(xor r.1.1 (fz r.1.2),fx r.1.2,fy r.1.2,fz r.1.2) := by
  rw [code,stable (s:=fx) rfl,stable (s:=fy) rfl,stable (s:=fz) rfl,
      stable (s:=all) rfl,rep_value]

theorem right_cancel : ∀ a b c : Bool,xor b a=xor c a → b=c := by decide

theorem read_bit (s : State Port) (b : Bool) (x : State Port) (i : Port) :
    move s b x i=xor (x i) (s i && b) := by
  cases b <;> simp [move,xorState]

theorem code_inj : Function.Injective code := by
  rintro ⟨⟨b,i⟩,a,z,y,x⟩ ⟨⟨b',j⟩,a',z',y',x'⟩ h
  have k := congrArg syndrome h
  simp only [code_value,Prod.mk.injEq] at k
  have e := port_unique i j k.2.1 k.2.2.1 k.2.2.2
  subst j
  have d := right_cancel _ _ _ k.1
  subst b'
  have r := congrFun h 0
  have s := congrFun h 1
  have t := congrFun h 3
  have u := congrFun h 7
  simp (config := { decide := true }) [code,read_bit,all,fx,fy,fz] at r s t u
  subst a'
  simp at s t u
  subst x'; subst y'; subst z'
  rfl

theorem code_bij : Function.Bijective code := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨code_inj,by simp [State,Port,Fintype.card_fun,Fintype.card_prod]⟩
#print axioms code_bij
end Grid166
