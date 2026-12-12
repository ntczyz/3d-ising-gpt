import OrbitStar149

/-! Build a graph starting from a three-leaf star. Attach as many
    vertices as needed, then add arbitrary edges across the two colors.
    Port toggles are the unconditioned spin-mask toggles, not gates. -/
namespace Orbit149
structure Kit (X I : Type) where
  net : Net X
  atSite : I → Port X
  valid : Valid net
  full : Full net
  fits : ∀ i, Fits net (atSite i)
  stable : ∀ (i j : I) x, (atSite i).flag ((atSite j).toggle x)=(atSite i).flag x
  invol : ∀ i x, (atSite i).toggle ((atSite i).toggle x)=x
  commute : ∀ i j x, (atSite i).toggle ((atSite j).toggle x)=
    (atSite j).toggle ((atSite i).toggle x)
  rev : ∀ x y, net.edge x y → net.edge y x

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def star : Kit Star.State (Fin 4) where
  net := Star.net
  atSite := Star.port
  valid := Star.valid
  full := Star.full
  fits := Star.fits
  stable := by decide
  invol := by decide
  commute := by decide
  rev := by
    rintro x y ⟨j,rfl⟩
    exact ⟨j,(Star.stable x j).2.2⟩

namespace Kit
variable {X I : Type} (g : Kit X I)
def newPort (i : I) : Option I → Port (X × Bits)
  | some j => lift (g.atSite j)
  | none => last (g.atSite i)

def attach (i : I) : Kit (X × Bits) (Option I) where
  net := grow g.net (g.atSite i)
  atSite := g.newPort i
  valid := valid_grow g.valid (g.fits i)
  full := full_grow g.valid (g.fits i) g.full
  fits := by
    intro j
    cases j with
    | none => exact last_fits (g.fits i)
    | some k => exact lift_fits _ (g.fits k)
  stable := by
    rintro ( _ | a ) ( _ | b ) ⟨x,s,f⟩ <;> first | rfl | exact g.stable a b x
  invol := by
    rintro ( _ | a ) ⟨x,s,f⟩
    · simp [newPort,last]
    · exact Prod.ext (g.invol a x) rfl
  commute := by
    rintro ( _ | a ) ( _ | b ) ⟨x,s,f⟩ <;> first | rfl | exact Prod.ext (g.commute a b x) rfl
  rev := by
    intro x y e
    change Move g.net (g.atSite i) x y at e
    cases e with
    | old d h => exact .old d (g.rev _ _ h)
    | site x f =>
      have w := Move.site (p:=g.atSite i) (N:=g.net) x (!f)
      simp only [Bool.not_not] at w
      exact w
    | bridge x s f k =>
      have d : (g.atSite i).flag ((g.atSite i).toggle x) ≠ f := by
        rw [g.stable]
        exact k
      have w := Move.bridge (N:=g.net) (p:=g.atSite i) _ (!s) f d
      rw [g.invol,Bool.not_not] at w
      exact w

def joint (i j : I) (x : X) := (g.atSite j).toggle ((g.atSite i).toggle x)
theorem flip_twice (i j : I) (x : X) : g.joint i j (g.joint i j x)=x := by
  unfold joint
  rw [g.commute i j, g.invol, g.invol]
theorem flag_joint (i j k : I) (x : X) :
    (g.atSite k).flag (g.joint i j x)=(g.atSite k).flag x := by
  simp only [joint,g.stable]
theorem diff_live {i j : I} {x : X} (e : (g.atSite i).flag x ≠ (g.atSite j).flag x) :
    g.net.quiet x=none := by
  cases h : g.net.quiet x with
  | none => rfl
  | some f => exact False.elim (e (((g.fits i).exit _ _ h).1.trans
      ((g.fits j).exit _ _ h).1.symm))

theorem extra (i j : I) (c : (g.atSite i).black ≠ (g.atSite j).black) (x : X)
    (e : (g.atSite i).flag x ≠ (g.atSite j).flag x) :
    g.net.grade x=g.net.grade (g.joint i j x) ∧ g.net.quiet x=g.net.quiet (g.joint i j x) := by
  constructor
  · simp only [joint,(g.fits i).change,(g.fits j).change,g.stable]
    have k : ∀ a b d f : Bool, a≠b → d≠f → xor d a=xor f b := by decide
    rw [k _ _ _ _ c e,inverse_code]
  · rw [g.diff_live e,g.diff_live (i:=i) (j:=j) (x:=g.joint i j x) (by
      rw [g.flag_joint,g.flag_joint]; exact e)]

def close (i j : I) (c : (g.atSite i).black ≠ (g.atSite j).black) : Kit X I where
  net := {g.net with edge := fun x y => g.net.edge x y ∨
    (g.atSite i).flag x ≠ (g.atSite j).flag x ∧ y=g.joint i j x}
  atSite := g.atSite
  valid := by
    constructor
    · rintro x y (h | ⟨h,rfl⟩)
      · exact g.valid.label _ _ h
      · exact (g.extra i j c x h).1
    · rintro x y (h | ⟨h,rfl⟩)
      · exact g.valid.dead _ _ h
      · exact (g.extra i j c x h).2
  full := by
    intro x y hx hy e
    have k := g.full x y hx hy e
    clear hx hy e
    induction k with
    | refl x => exact .refl _
    | step h => exact .step (.inl h)
    | symm _ ih => exact .symm ih
    | trans _ _ a b => exact .trans a b
  fits := by
    intro k
    exact ⟨(g.fits k).change,(g.fits k).same,(g.fits k).exit,(g.fits k).room⟩
  stable := g.stable
  invol := g.invol
  commute := g.commute
  rev := by
    rintro x y (h | ⟨h,rfl⟩)
    · exact .inl (g.rev _ _ h)
    · exact .inr ⟨by rw [g.flag_joint,g.flag_joint]; exact h,(g.flip_twice i j x).symm⟩

theorem orbit_iff (x y : X) (hx : g.net.quiet x=none) (hy : g.net.quiet y=none) :
    Can g.net x y ↔ g.net.grade x=g.net.grade y :=
  ⟨fun h => (preserved g.valid h).1, g.full x y hx hy⟩
#print axioms star
#print axioms attach
#print axioms close
#print axioms orbit_iff
end Kit
end Orbit149
