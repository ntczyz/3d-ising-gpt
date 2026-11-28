import WalkWords105
namespace WordCount105
open CoreIndex105 CoreParity105 WalkWords105
open Sparse57 (Point)
open BigOperators

def lateral : Dir → Choice
  | (i,b) => if i=0 then none else if i=1 then some (b,b) else some (b,!b)

def backwards (v : Dir) : Bool := decide (v=(0,false))

theorem separates (a b : Dir) : lateral a=lateral b → backwards a=backwards b → a=b := by
  revert a b; decide

def flips {n : ℕ} (v : Fin n → Dir) := Finset.univ.filter (fun i => backwards (v i)=true)

noncomputable def pack {n : ℕ} (v : Fin n → Dir) : Index n :=
  let S := support (fun i => lateral (v i))
  let atIdx := fun i : Fin S.card => (lateral (v (((numbering S).symm i).val))).getD (false,false)
  ⟨S,Finset.univ.filter (fun i => (atIdx i).1=true),Finset.univ.filter (fun i => (atIdx i).2=true)⟩

theorem unpack {n : ℕ} (v : Fin n → Dir) :
    fill (pack v).1 (pack v).2 = fun i => lateral (v i) := by
  funext i
  let S := support (fun i => lateral (v i))
  by_cases h : i∈S
  · change fill S _ i=_
    have ne : lateral (v i)≠none := (Finset.mem_filter.mp h).2
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp ne
    rcases c with ⟨a,b⟩
    simp [fill,pack,S,h,show i∈support (fun i => lateral (v i)) from h,hc]
  · have no : lateral (v i)=none := by simpa [S,support] using h
    simp [fill,pack,h,no,show i∉support (fun i => lateral (v i)) from h]

theorem inject {n : ℕ} : Function.Injective (fun v : Fin n → Dir => (pack v,flips v)) := by
  intro v w h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  have e := congrArg (fun p : Index n => fill p.1 p.2) a
  change fill (pack v).1 (pack v).2 = fill (pack w).1 (pack w).2 at e
  rw [unpack,unpack] at e
  funext i
  apply separates _ _ (congrFun e i)
  have s : i∈flips v ↔ i∈flips w := by rw [show flips v=flips w from b]
  simpa [flips] using s

theorem transverse (p : Point) (v : Dir) :
    (nextPt p v).2 = p.2 + move (lateral v) := by
  obtain ⟨i,b⟩ := v
  rcases p with ⟨x,y,z⟩
  fin_cases i <;> cases b <;> simp [nextPt,Incident102.tip,before,lateral,move,Return100.step,sub_eq_add_neg]

theorem axial (p : Point) (v : Dir) :
    (nextPt p v).1 = p.1 + (if lateral v=none then 1 else 0) -
      2*(if backwards v then 1 else 0) := by
  obtain ⟨i,b⟩ := v
  rcases p with ⟨x,y,z⟩
  fin_cases i <;> cases b <;> simp [nextPt,Incident102.tip,before,lateral,backwards,sub_eq_add_neg]
  omega

def delta (v : Dir) : Point :=
  ((if lateral v=none then 1 else 0)-2*(if backwards v then 1 else 0),move (lateral v))

theorem advance (p : Point) (v : Dir) : nextPt p v=p+delta v := by
  apply Prod.ext
  · change (nextPt p v).1 = p.1 + _
    rw [axial]; dsimp [delta]; ring
  · exact transverse p v

theorem displacement {n : ℕ} (p : Point) (v : Fin n → Dir) :
    finish p (List.ofFn v) = p+∑ i,delta (v i) := by
  induction n generalizing p with
  | zero => simp [WalkWords105.finish]
  | succ n ih =>
    rw [List.ofFn_succ,WalkWords105.finish,ih,Fin.sum_univ_succ,advance,add_assoc]

theorem exact_endpoint {n : ℕ} (v : Fin n → Dir) :
    finish 0 (List.ofFn v) =
    ((n:ℤ)-(pack v).1.card-2*(flips v).card,Return100.endAt (pack v).2.1 (pack v).2.2) := by
  rw [displacement,zero_add]
  apply Prod.ext
  · rw [show (∑ i,delta (v i)).1 = ∑ i,(delta (v i)).1 from map_sum (AddMonoidHom.fst ℤ (ℤ×ℤ)) _ _]
    simp only [delta,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole]
    have comp : Finset.univ.filter (fun i => lateral (v i)=none) = (pack v).1ᶜ := by
      ext i; simp [pack,support]
    rw [comp,Finset.card_compl]
    dsimp [flips]
    rw [Nat.cast_sub (Finset.card_le_univ _)]
    simp
  · rw [show (∑ i,delta (v i)).2 = ∑ i,(delta (v i)).2 from map_sum (AddMonoidHom.snd ℤ (ℤ×ℤ)) _ _]
    have h := endpoint (pack v).1 (pack v).2
    rw [unpack] at h
    exact h

noncomputable def classWords (n k p : ℕ) := (Finset.univ : Finset (Fin n → Dir)).filter (fun v =>
  (pack v).1.card=k ∧ (flips v).card=p ∧ Return100.endAt (pack v).2.1 (pack v).2.2=0)

def classes (n k p : ℕ) : Finset ((S : Finset (Fin n)) × (Word S.card × Finset (Fin n))) :=
  (Finset.univ.powersetCard k).sigma (fun S => Return100.returning S.card ×ˢ Sᶜ.powersetCard p)

theorem card_classes (n k p : ℕ) :
    (classes n k p).card = n.choose k * ((Return100.returning k).card * (n-k).choose p) := by
  rw [classes,Finset.card_sigma]
  calc
    _ = ∑ _S∈(Finset.univ : Finset (Fin n)).powersetCard k,
        (Return100.returning k).card * (n-k).choose p := by
      apply Finset.sum_congr rfl
      intro S hS
      have hk : S.card=k := (Finset.mem_powersetCard.mp hS).2
      subst k
      simp [Finset.card_product,Finset.card_powersetCard,Finset.card_compl]
    _ = _ := by simp [Finset.card_powersetCard]

noncomputable def key {n : ℕ} (v : Fin n → Dir) :
    (S : Finset (Fin n)) × (Word S.card × Finset (Fin n)) :=
  ⟨(pack v).1,(pack v).2,flips v⟩

theorem key_inj {n : ℕ} : Function.Injective (@key n) := by
  intro a b h
  apply inject
  exact congrArg (fun q : (S : Finset (Fin n)) × (Word S.card × Finset (Fin n)) =>
    ((⟨q.1,q.2.1⟩ : Index n),q.2.2)) h

theorem count_bound (n k p : ℕ) :
    (classWords n k p).card ≤ n.choose k*((Return100.returning k).card*(n-k).choose p) := by
  rw [←card_classes,←Finset.card_image_of_injective (classWords n k p) key_inj]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hk,hp,cl⟩ := (Finset.mem_filter.mp hv).2
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hk⟩,Finset.mem_product.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨by simp,cl⟩
  · apply Finset.mem_powersetCard.mpr
    refine ⟨?_,hp⟩
    intro i hi
    have h : backwards (v i)=true := (Finset.mem_filter.mp hi).2
    have e : v i=(0,false) := of_decide_eq_true h
    simp [key,pack,support,e,lateral]

def assemble : Choice → Bool → Dir
  | none,b => (0,!b)
  | some (a,b),_ => (if a=b then 1 else 2,a)

theorem assembles (c : Choice) (h : Bool) :
    lateral (assemble c h)=c ∧ backwards (assemble c h)=(if c=none then h else false) := by
  revert c h; decide

theorem pack_eq {n : ℕ} (i j : Index n) (h : fill i.1 i.2=fill j.1 j.2) : i=j := by
  obtain ⟨S,p⟩ := i; obtain ⟨U,q⟩ := j
  have e : S=U := (support_fill S p).symm.trans ((congrArg support h).trans (support_fill U q))
  subst U
  rw [inj_word S p q h]

theorem exact_count (n k p : ℕ) :
    (classWords n k p).card = n.choose k*((Return100.returning k).card*(n-k).choose p) := by
  rw [←card_classes,←Finset.card_image_of_injective (classWords n k p) key_inj]
  apply le_antisymm
  · rw [Finset.card_image_of_injective _ key_inj,card_classes]; apply count_bound
  apply Finset.card_le_card
  rintro ⟨S,q,U⟩ h
  obtain ⟨hS,hqU⟩ := Finset.mem_sigma.mp h
  obtain ⟨hq,hU⟩ := Finset.mem_product.mp hqU
  obtain ⟨hdis,hp⟩ := Finset.mem_powersetCard.mp hU
  let v := fun i => assemble (fill S q i) (decide (i∈U))
  have lat : (fun i => lateral (v i))=fill S q := funext (fun _ => (assembles _ _).1)
  have pk : pack v=⟨S,q⟩ := pack_eq _ _ ((unpack _).trans lat)
  have fl : flips v=U := by
    ext i
    have a := (assembles (fill S q i) (decide (i∈U))).2
    by_cases hi : i∈U
    · have ex : i∉S := Finset.mem_compl.mp (hdis hi)
      simp [flips,v,fill,hi,ex,backwards,assemble]
    · simp only [flips,Finset.mem_filter,Finset.mem_univ,true_and,v,a]
      simp [hi]
  apply Finset.mem_image.mpr
  refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · simp only [pk,fl]
    refine ⟨(Finset.mem_powersetCard.mp hS).2,hp,?_⟩
    exact (congrArg (fun (i : Index n) => Return100.endAt i.2.1 i.2.2) pk).trans (Finset.mem_filter.mp hq).2
  · unfold key
    rw [fl]
    exact congrArg (fun (i : Index n) => (⟨i.1,i.2,U⟩ : (S : Finset (Fin n)) × (Word S.card × Finset (Fin n)))) pk

end WordCount105






