import Axis166Integrate
namespace Axis166

theorem halves {g : F} (p : planar g) :
    X (Y g)=Y (X (A g)) ∧ X (Z g)=X (Z (C g)) ∧ Y (Z g)=Z (Y (Bp g)) := by
  have e := decompose p
  constructor
  · conv_lhs => rw [e]
    simp only [xadd,yadd,yc,XY,xb,yzero,xzero,add_zero]
  constructor
  · conv_lhs => rw [e]
    simp only [xadd,zadd,za,XZ,xb,zzero,xzero,zero_add]
  · conv_lhs => rw [e]
    simp only [yadd,zadd,za,YZ,yc,zzero,yzero,zero_add,add_zero]

def Represents (g u v w h : F) :=
  planar h ∧ h 0 0 0=0 ∧ X h=u+X (A g) ∧ Y h=v+Y (Bp g) ∧ Z h=w+Z (C g)

theorem split_pair (a b c : F) : a+b+c=0 ↔ b+a=c := by
  rw [add_comm a b]
  exact ⟨fun t => (eq_neg_of_add_eq_zero_left t).trans (negF _),fun t => by rw [t,twiceF]⟩

theorem curl_iff {g u v w : F} (p : planar g) :
    Curl (u+X (A g)) (v+Y (Bp g)) (w+Z (C g)) ↔
    X (Y g)+Y u+X v=0 ∧ X (Z g)+Z u+X w=0 ∧ Y (Z g)+Z v+Y w=0 := by
  obtain ⟨r,s,t⟩ := halves p
  have a : Y (Z (C g))=0 := by rw [YZ,yc,zzero]
  have b : X (Y (Bp g))=0 := by rw [XY,xb,yzero]
  have e : X (Z g)+Z u+X w=0 ↔ Z u=X w+X (Z g) := by
    rw [add_assoc,add_comm (Z u),←add_assoc,split_pair]
    exact eq_comm
  rw [e,split_pair,split_pair (Y (Z g)),r,s,t]
  constructor
  · intro k
    exact ⟨by simpa only [xadd,yadd,b,add_zero] using k.xy,
      by simpa only [zadd,xadd,←XZ,za,xzero,add_zero] using k.xz,
      by simpa only [zadd,yadd,a,add_zero] using k.yz⟩
  · rintro ⟨d,f,j⟩
    constructor
    · simpa only [xadd,yadd,b,add_zero] using d
    · simpa only [zadd,xadd,←XZ,za,xzero,add_zero] using f
    · simpa only [zadd,yadd,a,add_zero] using j

theorem forward {g u v w : F} (c : Conditions g u v w) :
    planar g ∧ ∃! h : F,Represents g u v w h := by
  obtain ⟨p,q,_⟩ := three c
  obtain ⟨h,j,a,b,d⟩ := integrate ((curl_iff p).mpr ⟨c.xy,c.xz,c.yz⟩)
  have z : planar h := by
    unfold planar
    rw [XY,XZ,a,zadd,←XZ,za,xzero,add_zero,q]
  refine ⟨p,h,⟨z,j,a,b,d⟩,?_⟩
  rintro f ⟨_,i,r,s,t⟩
  exact unique (r.trans a.symm) (s.trans b.symm) (t.trans d.symm) (i.trans j.symm)

theorem backward {g u v w h : F} (p : planar g) (e : Represents g u v w h) :
    Conditions g u v w := by
  obtain ⟨z,_,a,b,d⟩ := e
  have k : Curl (u+X (A g)) (v+Y (Bp g)) (w+Z (C g)) := by
    rw [←a,←b,←d]
    exact ⟨(XY _).symm,(XZ _).symm,(YZ _).symm⟩
  obtain ⟨i,j,l⟩ := (curl_iff p).mp k
  have r := z
  unfold planar at z p r
  rw [XY,XZ,a,zadd,←XZ,za,xzero,add_zero] at z
  have q : X (Z (Y (Bp g)))=0 := by rw [XZ,XY,xb,yzero,zzero]
  rw [YZ,b,zadd,xadd,q,add_zero] at r
  refine ⟨i,j,l,?_⟩
  have y := congrArg Y j
  simp only [yadd,yzero,←XY,p,z,zero_add] at y
  rw [p,z,r,y,add_zero,add_zero,add_zero]

#print axioms forward
#print axioms backward
end Axis166
