import Lean.Data.HashMap
import Mathlib.Tactic.Ring

namespace BulkOdd143
abbrev Coeff := Array ℤ
/-- p stores the non-leading coefficients of a monic cyclotomic polynomial. -/
def red (p a : Coeff) : Coeff := Id.run do
  let mut v := a ++ Array.mkArray p.size 0
  for k in [0:v.size-p.size] do
    let n := v.size-1-k
    let h := v[n]!
    for i in [0:p.size] do
      let j := n-p.size+i
      v := v.set! j (v[j]!-h*p[i]!)
  return v.extract 0 p.size
def plus (p a b : Coeff) : Coeff := (Array.range p.size).map (fun i => a[i]!+b[i]!)
def times (p a b : Coeff) : Coeff := Id.run do
  let mut v := Array.mkArray (a.size+b.size) (0:ℤ)
  for i in [0:a.size] do
    for j in [0:b.size] do
      v := v.set! (i+j) (v[i+j]!+a[i]!*b[j]!)
  return red p v
def const (p : Coeff) (k : ℤ) := red p #[k]
def factor (p : Coeff) (e : ℕ) := red p (#[1] ++ Array.mkArray (e-1) 0 ++ #[-1])
structure Row where
  cuts : List ℕ
  count : ℕ
  amp : Coeff   -- r² times the amplitude
  deriving Inhabited
structure Case where
  r : ℕ
  phi : Coeff
  shapes : Array Row
  cross : Array (ℕ × ℕ × ℕ)
  total : Coeff -- r⁴ times the complete bulk coefficient
  off : Coeff   -- r⁴ times the off-diagonal contribution
  verts : ℕ
  multiplicities : List (ℕ × ℕ)
  deriving Inhabited

def check (c : Case) : Bool := Id.run do
  let p := c.phi
  let mut diagonal := const p 0
  for row in c.shapes do
    let mut denom := times p (factor p 1) (factor p 1)
    for b in row.cuts do
      denom := times p denom (times p (factor p (b+1)) (factor p (c.r-b)))
    if times p denom row.amp != const p ((c.r:ℤ)^2*(-2)^(c.r-1)) then return false
    diagonal := plus p diagonal ((times p row.amp row.amp).map (fun x => (row.count:ℤ)*x))
  let mut cross := const p 0
  let mut nr := 0
  for (i,j,n) in c.cross do
    cross := plus p cross ((times p c.shapes[i]!.amp c.shapes[j]!.amp).map (fun x => (n:ℤ)*x))
    nr := nr+n
  let n := c.shapes.foldl (fun s x => s+x.count) 0
  return cross==c.off && plus p diagonal cross==c.total &&
    c.multiplicities.foldl (fun a x => a+x.2) 0==c.verts &&
    c.multiplicities.foldl (fun a x => a+x.1*x.2) 0==n &&
    c.multiplicities.foldl (fun a x => a+x.1*x.1*x.2) 0==n+nr

def case2 : Case := ⟨2,#[1],#[
  ⟨[],4,#[-2]⟩],
  #[],
  #[16],#[0],4,[(1,4)]⟩

def case3 : Case := ⟨3,#[1,1],#[
  ⟨[1],18,#[4,0]⟩],
  #[],
  #[288,0],#[0,0],18,[(1,18)]⟩

def case4 : Case := ⟨4,#[1,0],#[
  ⟨[1, 1],76,#[-8,0]⟩],
  #[],
  #[4864,0],#[0,0],76,[(1,76)]⟩

def case5 : Case := ⟨5,#[1,1,1,1],#[
  ⟨[1, 1, 1],28,#[0,0,-16,-16]⟩,
  ⟨[1, 1, 2],344,#[16,0,0,0]⟩],
  #[(1,1,16)],
  #[99328,0,-7168,-7168],#[4096,0,0,0],364,[(1,356),(2,8)]⟩

def case6 : Case := ⟨6,#[1,-1],#[
  ⟨[1, 1, 1, 2],408,#[-64,0]⟩,
  ⟨[1, 1, 2, 2],1392,#[-32,0]⟩],
  #[(1,1,80),(0,1,96),(0,0,16)],
  #[3440640,0],#[344064,0],1704,[(1,1608),(2,96)]⟩

def case7 : Case := ⟨7,#[1,1,1,1,1,1],#[
  ⟨[1, 1, 1, 1, 3],130,#[64,0,-64,-128,-128,-64]⟩,
  ⟨[1, 1, 1, 2, 2],1760,#[64,0,0,-64,-64,0]⟩,
  ⟨[1, 1, 1, 2, 3],1376,#[0,0,-64,-64,-64,-64]⟩,
  ⟨[1, 1, 2, 2, 3],5872,#[64,0,0,0,0,0]⟩],
  #[(3,3,612),(1,3,768),(0,3,136),(2,2,256),(1,1,184),(0,1,48),(0,0,4)],
  #[54910976,0,-19087360,-48734208,-48734208,-19087360],#[9207808,0,-3047424,-9977856,-9977856,-3047424],8268,[(1,7498),(2,704),(3,32),(4,34)]⟩

def case8 : Case := ⟨8,#[1,0,0,0],#[
  ⟨[1, 1, 1, 1, 2, 3],1824,#[-512,-384,0,384]⟩,
  ⟨[1, 1, 1, 1, 3, 3],236,#[-384,-256,0,256]⟩,
  ⟨[1, 1, 1, 2, 2, 2],2176,#[-256,-256,0,256]⟩,
  ⟨[1, 1, 1, 2, 2, 3],12288,#[-256,-128,0,128]⟩,
  ⟨[1, 1, 1, 2, 3, 3],6192,#[-128,-128,0,128]⟩,
  ⟨[1, 1, 2, 2, 3, 3],23744,#[-128,0,0,0]⟩],
  #[(5,5,2504),(4,4,648),(3,5,3216),(2,5,1072),(3,3,1536),(4,5,592),(3,4,2208),(2,3,608),(0,3,1136),(0,0,128),(0,4,336),(0,5,1312),(0,2,240),(2,2,144),(2,4,192),(1,1,32)],
  #[4617076736,2877030400,0,-2877030400],#[1206124544,819986432,0,-819986432],40320,[(1,35332),(2,4300),(3,312),(4,348),(6,12),(8,16)]⟩

def case9 : Case := ⟨9,#[1,0,0,1,0,0],#[
  ⟨[1, 1, 1, 1, 1, 3, 3],276,#[2304,1024,-1024,0,-1792,-2816]⟩,
  ⟨[1, 1, 1, 1, 2, 2, 3],2592,#[1280,768,-768,0,-1024,-1792]⟩,
  ⟨[1, 1, 1, 1, 2, 2, 4],6548,#[1536,256,-256,0,-1024,-1280]⟩,
  ⟨[1, 1, 1, 1, 2, 3, 3],6768,#[1024,256,-256,0,-768,-1024]⟩,
  ⟨[1, 1, 1, 1, 2, 3, 4],4528,#[768,512,-512,0,-512,-1024]⟩,
  ⟨[1, 1, 1, 1, 3, 3, 4],1772,#[768,256,-256,0,-256,-512]⟩,
  ⟨[1, 1, 1, 2, 2, 2, 3],23776,#[768,0,0,0,-512,-512]⟩,
  ⟨[1, 1, 1, 2, 2, 3, 3],20416,#[256,256,-256,0,-256,-512]⟩,
  ⟨[1, 1, 1, 2, 2, 3, 4],53056,#[512,0,0,0,-256,-256]⟩,
  ⟨[1, 1, 1, 2, 3, 3, 4],23568,#[256,256,-256,0,0,-256]⟩,
  ⟨[1, 1, 2, 2, 3, 3, 4],97936,#[256,0,0,0,0,0]⟩],
  #[(8,10,17648),(8,8,13008),(10,10,14636),(7,9,7744),(9,9,2976),(6,8,9296),(6,10,12000),(4,9,1456),(4,7,592),(3,5,896),(3,3,832),(2,8,5584),(2,2,944),(2,10,4496),(3,8,3616),(3,10,4992),(5,8,624),(7,7,3680),(2,6,2896),(0,1,96),(1,9,1520),(1,7,2880),(0,9,304),(0,7,192),(3,6,3392),(2,3,1248),(6,6,3280),(5,6,512),(5,10,112),(4,4,816),(1,1,272),(5,5,244),(1,4,368),(0,4,112),(2,5,24)],
  #[234603675648,67989667840,-67989667840,0,-160322813952,-228312481792],#[81551949824,22933929984,-22933929984,0,-57122488320,-80056418304],199622,[(1,168968),(2,24666),(3,2720),(4,2626),(5,184),(6,184),(7,80),(8,164),(10,2),(12,16),(13,8),(15,4)]⟩

def case10 : Case := ⟨10,#[1,-1,1,-1],#[
  ⟨[1, 1, 1, 1, 1, 2, 3, 3],520,#[-26624,0,-16384,16384]⟩,
  ⟨[1, 1, 1, 1, 1, 2, 3, 4],4264,#[-21504,0,-13312,13312]⟩,
  ⟨[1, 1, 1, 1, 1, 3, 3, 4],2776,#[-13312,0,-8192,8192]⟩,
  ⟨[1, 1, 1, 1, 2, 2, 2, 4],19056,#[-13312,0,-8192,8192]⟩,
  ⟨[1, 1, 1, 1, 2, 2, 3, 3],20320,#[-10240,0,-6144,6144]⟩,
  ⟨[1, 1, 1, 1, 2, 2, 3, 4],55728,#[-8192,0,-5120,5120]⟩,
  ⟨[1, 1, 1, 1, 2, 2, 4, 4],20672,#[-6656,0,-4096,4096]⟩,
  ⟨[1, 1, 1, 1, 2, 3, 3, 4],41408,#[-5120,0,-3072,3072]⟩,
  ⟨[1, 1, 1, 1, 2, 3, 4, 4],28800,#[-4096,0,-2560,2560]⟩,
  ⟨[1, 1, 1, 1, 3, 3, 4, 4],5256,#[-2560,0,-1536,1536]⟩,
  ⟨[1, 1, 1, 2, 2, 2, 3, 3],81728,#[-4096,0,-2048,2048]⟩,
  ⟨[1, 1, 1, 2, 2, 2, 3, 4],96960,#[-3072,0,-2048,2048]⟩,
  ⟨[1, 1, 1, 2, 2, 3, 3, 4],179952,#[-2048,0,-1024,1024]⟩,
  ⟨[1, 1, 1, 2, 2, 3, 4, 4],205408,#[-1536,0,-1024,1024]⟩,
  ⟨[1, 1, 1, 2, 3, 3, 4, 4],100016,#[-1024,0,-512,512]⟩,
  ⟨[1, 1, 2, 2, 3, 3, 4, 4],395776,#[-512,0,0,0]⟩],
  #[(12,15,21600),(14,15,6176),(4,15,3920),(13,15,55632),(7,15,19184),(12,14,35824),(4,12,16576),(12,13,43376),(7,12,2320),(4,14,6144),(13,14,9136),(7,14,2032),(4,13,5424),(4,7,2848),(7,13,9216),(6,13,10560),(6,12,3760),(15,15,57680),(8,12,2816),(8,13,3952),(11,15,44784),(5,8,7968),(7,8,5776),(5,7,5584),(13,13,30136),(5,12,15600),(5,14,7216),(8,14,7280),(7,7,6424),(7,11,6832),(5,6,3488),(6,15,1680),(5,13,17744),(5,15,26688),(5,5,7832),(1,8,912),(3,8,1376),(1,5,1904),(1,3,992),(1,14,1696),(3,5,9520),(3,14,3328),(14,14,13536),(11,11,20720),(10,11,10592),(5,11,21376),(5,10,12208),(10,15,25488),(10,13,21088),(12,12,34136),(7,9,2656),(1,12,2032),(3,12,12624),(3,13,8288),(11,12,8320),(8,11,5552),(7,10,8896),(2,14,1968),(2,5,976),(3,4,4256),(4,10,8480),(4,4,1512),(4,5,4928),(4,8,2944),(1,4,1504),(3,15,6960),(3,10,4752),(3,3,1400),(3,7,1152),(8,15,2096),(1,15,992),(10,12,21568),(8,10,3872),(10,14,4336),(1,10,1200),(1,7,768),(1,13,3600),(10,10,7656),(11,13,16640),(11,14,2592),(6,10,944),(8,8,4744),(6,6,3056),(6,7,976),(1,11,672),(4,11,2944),(2,2,376),(0,7,1088),(3,11,6048),(2,4,1232),(2,8,1088),(2,12,912),(2,3,304),(2,10,432),(2,13,368),(3,6,1744),(6,14,1072),(1,6,928),(2,7,400),(4,6,1008),(6,8,416),(6,11,416),(2,11,64),(2,15,64),(2,6,496),(0,0,72),(1,2,144),(9,9,696),(1,1,160),(0,9,192)],
  #[43451513044992,0,26706674974720,-26706674974720],#[18411853709312,0,11353184010240,-11353184010240],995504,[(1,815448),(2,138748),(3,18240),(4,16532),(5,1856),(6,1764),(7,888),(8,1408),(9,88),(10,124),(11,56),(12,180),(13,56),(15,48),(16,28),(20,40)]⟩

def cases := #[case2,case3,case4,case5,case6,case7,case8,case9,case10]
theorem exact_weights_and_interference : cases.all check = true := by native_decide

/-- Direction reversal on a core edge exchanges b and r-1-b. -/
theorem reverse_factor {R : Type*} [CommRing R] (z : R) (r b : ℕ) (h : b+1 ≤ r) :
    (1-z^(b+1))*(1-z^(r-b)) =
    (1-z^((r-1-b)+1))*(1-z^(r-(r-1-b))) := by
  have h1 : (r-1-b)+1 = r-b := by omega
  have h2 : r-(r-1-b)=b+1 := by omega
  rw [h1,h2,mul_comm]
#print axioms exact_weights_and_interference
#print axioms reverse_factor
/-- Pad each normalized tree by one row and column to avoid coordinate wrap.
    Each transverse growth can extend the old bounding box by at most two,
    and for r ≤ 10 the occupied span is at most r+1 (initial span ≤2,
    every expanded old leaf preserves itself, and two opposite new neighbors
    cannot extend opposite sides of a nontrivial old span). -/
def packing := 2^256
def leftColumn := ((List.range 16).map fun i => (2:ℕ)^(16*i)).foldl (·+·) 0
def verts (h v : ℕ) := h ||| (h<<<1) ||| v ||| (v<<<16)
def branch (h v : ℕ) :=
  (h &&& (h<<<1) &&& (v ||| (v<<<16))) ||| (v &&& (v<<<16) &&& (h ||| (h<<<1)))
def low (n : ℕ) := n ^^^ (n &&& (n-1))
structure BitKey where
  val : ℕ
  code : UInt64
  deriving Inhabited
instance : BEq BitKey := ⟨fun a b => a.val == b.val⟩
instance : Hashable BitKey := ⟨fun a => a.code⟩
/-- Lean's default Nat hash ignores all high limbs. Include every 64-bit word
    of both edge boards so distinct translated trees stay cheap to deduplicate. -/
def indexKey (x : ℕ) : BitKey :=
  let lo := mixHash (mixHash x.toUInt64 (x>>>64).toUInt64)
                    (mixHash (x>>>128).toUInt64 (x>>>192).toUInt64)
  let hi := mixHash (mixHash (x>>>256).toUInt64 (x>>>320).toUInt64)
                    (mixHash (x>>>384).toUInt64 (x>>>448).toUInt64)
  ⟨x,mixHash lo hi⟩
abbrev Edges := Lean.HashMap BitKey Unit

def extend (r : ℕ) (trees : Edges) : Edges := Id.run do
  let mut dst : Edges := {}
  for (entry,_) in trees.toList do
    let t := entry.val
    let h := t%packing
    let v := t/packing
    let w := verts h v
    let mut leaves := w ^^^ branch h v
    for _ in [:r+1] do
      let a := low leaves
      leaves := leaves ^^^ a
      let opts := #[(a<<<1,a,0),(a>>>1,a>>>1,0),(a<<<16,0,a),(a>>>16,0,a>>>16)]
      for i in [:4] do
        let (b,e,g) := opts[i]!
        if (b &&& w) == 0 then
          for j in [i+1:4] do
            let (c,f,k) := opts[j]!
            if (c &&& w) == 0 then
              let added := b ||| c
              let dx := if (added &&& leftColumn) != 0 then 1 else 0
              let dy := if (added &&& 65535) != 0 then 16 else 0
              let key := ((h ||| e ||| f) ||| ((v ||| g ||| k) <<< 256)) <<< (dx+dy)
              dst := dst.insert (indexKey key) ()
  return dst

def shcode (ks : List ℕ) := ks.foldl (fun a b => a+16^(b-1)) 0

/-- Sum the number of branch sites below each true core edge. -/
def profileDFS (h v I r : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,_ => (0,0)
  | n+1,a,parent => Id.run do
    let mut size := 1
    let mut shape := 0
    let opts := #[(a<<<1,h &&& a),(a>>>1,(h<<<1) &&& a),
                  (a<<<16,v &&& a),(a>>>16,(v<<<16) &&& a)]
    for (b,edge) in opts do
      if edge != 0 && (I &&& b) != 0 && b != parent then
        let (k,subshape) := profileDFS h v I r n b a
        size := size+k
        shape := shape+subshape+16^(min k (r-1-k)-1)
    return (size,shape)

def countTrees (c : Case) (trees : Edges) : Bool := Id.run do
  let n := c.shapes.size
  let mut ids : Lean.HashMap ℕ ℕ := {}
  for i in [:n] do ids := ids.insert (shcode c.shapes[i]!.cuts) i
  let mut bySupport : Lean.HashMap BitKey (List ℕ) := {}
  let mut diag := Array.mkArray n 0
  for (entry,_) in trees.toList do
    let t := entry.val
    let h := t%packing
    let v := t/packing
    let I := branch h v
    let w := verts h v
    let (size,tag) := profileDFS h v I c.r (c.r-1) (low I) 0
    if size != c.r-1 then return false
    let some i := ids.find? tag | return false
    diag := diag.set! i (diag[i]!+1)
    bySupport := bySupport.insert (indexKey w) (i::(bySupport.find? (indexKey w)).getD [])
  let mut cross := Array.mkArray (n*n) 0
  let mut nsets := 0
  for (_,ls) in bySupport.toList do
    nsets := nsets+1
    let mut tail := ls
    for i in ls do
      tail := tail.tail!
      for j in tail do
        let k := min i j*n+max i j
        cross := cross.set! k (cross[k]!+2)
  let mut expected := Array.mkArray (n*n) 0
  for (i,j,k) in c.cross do expected := expected.set! (min i j*n+max i j) k
  return diag == c.shapes.map Row.count && nsets == c.verts && cross == expected

def sourceCheck (upTo : ℕ) : Bool := Id.run do
  let mut trees : Edges := {}
  trees := (trees.insert (indexKey (2^17)) ()).insert (indexKey (2^(256+17))) ()
  for r in [2:upTo+1] do
    trees := extend (r-1) trees
    if !(countTrees cases[r-2]! trees) then return false
  return true

theorem embedded_through_ten : sourceCheck 10 = true := by native_decide
#print axioms embedded_through_ten

end BulkOdd143
