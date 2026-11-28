import Geo29Cells
namespace Geo29
open Face
def decode : Cell → Bool × Bool × Bool × Bool → Child
  | .oct, (false,false,true,true) => .o0p
  | .oct, (true,true,false,false) => .o0m
  | .oct, (false,true,false,true) => .o1p
  | .oct, (true,false,true,false) => .o1m
  | .oct, (true,true,true,true) => .o2p
  | .oct, (false,false,false,false) => .o2m
  | .oct, (true,false,false,false) => .ot0
  | .oct, (false,false,true,false) => .ot1
  | .oct, (false,true,false,false) => .ot2
  | .oct, (false,false,false,true) => .ot3
  | .oct, (true,true,true,false) => .ot4
  | .oct, (true,false,true,true) => .ot5
  | .oct, (true,true,false,true) => .ot6
  | .oct, (false,true,true,true) => .ot7
  | .neg, (false,true,true,true) => .neg0
  | .neg, (true,true,true,false) => .neg1
  | .neg, (false,true,false,false) => .neg2
  | .neg, (false,false,true,false) => .neg3
  | .neg, (false,true,true,false) => .negc
  | .pos, (true,false,false,false) => .pos0
  | .pos, (false,false,false,true) => .pos1
  | .pos, (true,false,true,true) => .pos2
  | .pos, (true,true,false,true) => .pos3
  | .pos, (true,false,false,true) => .posc
  | .oct,_ => .o0p
  | .pos,_ => .pos0
  | .neg,_ => .neg0

theorem decoded_parent (c : Cell) (v : Bool × Bool × Bool × Bool) : (desc (decode c v)).outer=c := by
  obtain ⟨a,b,d,e⟩ := v
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide
set_option maxHeartbeats 5000000 in
theorem decode_bits (c : Cell) (R : ℤ) (p : P) (inside : region c (2*R) p) :
    (desc (decode c (signature c R p))).bits=signature c R p := by
  obtain ⟨x,y,z⟩ := p
  cases c with
  | oct =>
    cases e1 : code .oct R (x,y,z) mm <;> cases e2 : code .oct R (x,y,z) mp <;>
    cases e3 : code .oct R (x,y,z) pm <;> cases e4 : code .oct R (x,y,z) pp <;>
    simp only [signature,e1,e2,e3,e4] <;> first | rfl |
      (exfalso; simp [region,code,threshold,ell,sx,sy,OctaBins28.layer] at *; omega)
  | pos =>
    cases e1 : code .pos R (x,y,z) mm <;> cases e2 : code .pos R (x,y,z) mp <;>
    cases e3 : code .pos R (x,y,z) pm <;> cases e4 : code .pos R (x,y,z) pp <;>
    simp only [signature,e1,e2,e3,e4] <;> first | rfl |
      (exfalso; simp [region,code,threshold,ell,sx,sy,OctaBins28.layer] at *; omega)
  | neg =>
    cases e1 : code .neg R (x,y,z) mm <;> cases e2 : code .neg R (x,y,z) mp <;>
    cases e3 : code .neg R (x,y,z) pm <;> cases e4 : code .neg R (x,y,z) pp <;>
    simp only [signature,e1,e2,e3,e4] <;> first | rfl |
      (exfalso; simp [region,code,threshold,ell,sx,sy,OctaBins28.layer] at *; omega)
theorem roundtrip (j : Child) : decode (desc j).outer (desc j).bits=j := by
  cases j <;> decide
def lookup (c : Cell) (R : ℤ) (p : P) := decode c (signature c R p)
theorem unique_child (c : Cell) (R : ℤ) (p : P) (hp : region c (2*R) p) :
    ∃! j : Child, (desc j).outer=c ∧ region (desc j).inner R (translate p (desc j).shift R) := by
  let j := lookup c R p
  have parentj : (desc j).outer=c := decoded_parent _ _
  have hinside : region (desc j).outer (2*R) p := parentj ▸ hp
  have matchj : signature (desc j).outer R p=(desc j).bits := by
    rw [parentj]; exact (decode_bits _ _ _ hp).symm
  refine ⟨j,⟨parentj,(actual_child _ _ _ hinside).2 matchj⟩,?_⟩
  intro k hk
  have hm := (actual_child k R p (hk.1 ▸ hp)).1 hk.2
  rw [hk.1] at hm
  change k=decode c (signature c R p)
  rw [hm,←hk.1,roundtrip]
theorem owner_physically_same (c : Cell) (R : ℤ) (p : P) (d : Dir)
    (hp : region c (2*R) p) (hq : region c (2*R) (tip d p)) :
    owner c R p d=none ↔ lookup c R p=lookup c R (tip d p) := by
  rw [owner_none]
  constructor
  · intro e
    simp only [lookup,signature,e]
  · intro e
    have h := congrArg (fun j => (desc j).bits) e
    change (desc (decode c (signature c R p))).bits=(desc (decode c (signature c R (tip d p)))).bits at h
    rw [decode_bits _ _ _ hp,decode_bits _ _ _ hq] at h
    simp only [signature,Prod.mk.injEq] at h
    funext f
    cases f
    exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
end Geo29
