import Jet218
set_option autoImplicit false
namespace Cumulant218

structure Grade (R : Type) [CommRing R] where
  E : R→Prop
  O : R→Prop
  e0 : E 0
  e1 : E 1
  o0 : O 0
  eadd : ∀ {a b}, E a → E b → E (a+b)
  oadd : ∀ {a b}, O a → O b → O (a+b)
  eneg : ∀ {a}, E a → E (-a)
  oneg : ∀ {a}, O a → O (-a)
  ee : ∀ {a b}, E a → E b → E (a*b)
  eo : ∀ {a b}, E a → O b → O (a*b)
  sym : ∀ {a}, O a → E (a*a)
  pair : ∀ {a b}, O a → O b → E (2*a*b)
  unit : ∀ {a b}, E a → b*a=1 → E b

variable {R : Type} [CommRing R]

def Grade.plain (R : Type) [CommRing R] : Grade R where
  E _ := True
  O x := x=0
  e0 := trivial
  e1 := trivial
  o0 := rfl
  eadd _ _ := trivial
  oadd := by intros; simp_all
  eneg _ := trivial
  oneg := by intros; simp_all
  ee _ _ := trivial
  eo := by intros; simp_all
  sym _ := trivial
  pair _ _ := trivial
  unit _ _ := trivial

def Grade.prolong (F : Grade R) : Grade (Jet R) where
  E x := F.E x.val ∧ ∃b, F.O b ∧ x.top=2*b
  O x := F.O x.val ∧ F.E x.top
  e0 := ⟨F.e0,0,F.o0,by simp⟩
  e1 := ⟨F.e1,0,F.o0,by simp⟩
  o0 := ⟨F.o0,F.e0⟩
  eadd := by
    rintro x y ⟨h,a,p,w⟩ ⟨g,b,q,u⟩
    exact ⟨F.eadd h g,a+b,F.oadd p q,by rw [top_add,w,u,mul_add]⟩
  oadd := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨F.oadd a c,F.eadd b d⟩
  eneg := by
    rintro x ⟨h,a,p,w⟩
    exact ⟨F.eneg h,-a,F.oneg p,by rw [top_neg,w,mul_neg]⟩
  oneg := by
    rintro x ⟨a,b⟩
    exact ⟨F.oneg a,F.eneg b⟩
  ee := by
    rintro x y ⟨h,a,p,w⟩ ⟨g,b,q,u⟩
    refine ⟨F.ee h g,x.val*b+y.val*a,F.oadd (F.eo h q) (F.eo g p),?_⟩
    rw [top_mul,w,u]
    ring
  eo := by
    rintro x y ⟨h,a,p,w⟩ ⟨g,b⟩
    refine ⟨F.eo h g,?_⟩
    rw [top_mul,w]
    exact F.eadd (F.ee h b) (F.pair p g)
  sym := by
    rintro x ⟨a,b⟩
    refine ⟨F.sym a,x.top*x.val,F.eo b a,?_⟩
    rw [top_mul]
    ring
  pair := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    rw [two_mul,add_mul]
    refine ⟨?_,y.top*x.val+x.top*y.val,F.oadd (F.eo d a) (F.eo b c),?_⟩
    · rw [val_add,val_mul,←add_mul,←two_mul]
      exact F.pair a c
    · rw [top_add,top_mul]
      ring
  unit := by
    rintro x y ⟨h,a,p,w⟩ hy
    have eq : y.val*x.val=1 := congrArg Jet.val hy
    have e : y.val*x.top+y.top*x.val=0 := congrArg Jet.top hy
    have t := F.unit h eq
    refine ⟨t,-((y.val*y.val)*a),F.oneg (F.eo (F.ee t t) p),?_⟩
    rw [w] at e
    linear_combination y.val*e - y.top*eq

#print axioms Grade.plain
#print axioms Grade.prolong
end Cumulant218
