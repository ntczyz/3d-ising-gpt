import CoreBox105
namespace WalkWords105
open Sparse57 (Point)
open Incident102 (Edge tip)
open SourceTrail105 (Walk)
open BigOperators

abbrev Dir := Fin 3 × Bool
def before (p : Point) (i : Fin 3) : Point :=
  if i=0 then (p.1-1,p.2) else if i=1 then (p.1,p.2.1-1,p.2.2) else (p.1,p.2.1,p.2.2-1)
def bond (p : Point) (v : Dir) : Edge := (if v.2 then p else before p v.1,v.1)
def nextPt (p : Point) (v : Dir) : Point := if v.2 then tip (p,v.1) else before p v.1

def edges (p : Point) : List Dir → List Edge
  | [] => []
  | v::r => bond p v :: edges (nextPt p v) r

def finish (p : Point) : List Dir → Point
  | [] => p
  | v::r => finish (nextPt p v) r

theorem undo (p : Point) (i : Fin 3) : before (tip (p,i)) i=p := by
  rcases p with ⟨x,y,z⟩; fin_cases i <;> simp [before,tip]

theorem nb (p : Point) (v : Dir) : v.2=false → p ≠ (bond p v).1 := by
  rcases p with ⟨x,y,z⟩; rcases v with ⟨i,b⟩
  rintro rfl; fin_cases i <;> simp [before,bond] <;> omega

def read (p : Point) : List Edge → List Dir
  | [] => []
  | e::r => (e.2,decide (p=e.1)) :: read (if p=e.1 then tip e else e.1) r

theorem recovers (p : Point) (w : List Dir) : read p (edges p w)=w := by
  induction w generalizing p with
  | nil => rfl
  | cons v w ih =>
    rcases v with ⟨i,b⟩
    cases b
    · have h := nb p (i,false) rfl
      change p≠before p i at h
      simp [edges,read,bond,nextPt,h,ih]
    · simp [edges,read,bond,nextPt,ih]

theorem length (p : Point) (w : List Dir) : (edges p w).length=w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons v w ih => simp [edges,ih]

theorem represents {p q : Point} {w : List Edge} (walk : Walk Prod.fst tip p w q) :
    ∃ v : List Dir, edges p v=w ∧ finish p v=q := by
  induction walk with
  | stop p => exact ⟨[],rfl,rfl⟩
  | forward e _ ih =>
    obtain ⟨v,h,g⟩ := ih
    exact ⟨(e.2,true)::v,by simpa [edges,bond,nextPt] using h,by simpa [finish,nextPt] using g⟩
  | backward e _ ih =>
    rcases e with ⟨p,i⟩
    obtain ⟨v,h,g⟩ := ih
    exact ⟨(i,false)::v,by simpa [edges,bond,nextPt,undo] using h,by simpa [finish,nextPt,undo] using g⟩

theorem liftWalk {V I W : Type*} {a b : I → V} {c d : I → W}
    {x y : V} {w : List I} (h : Walk a b x w y) (f : V → W)
    (ha : ∀ e∈w, f (a e)=c e) (hb : ∀ e∈w, f (b e)=d e) :
    Walk c d (f x) w (f y) := by
  induction h with
  | stop _ => exact .stop _
  | forward e _ ih =>
    rw [ha e (by simp)]
    apply Walk.forward
    rw [←hb e (by simp)]
    exact ih (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz]))
  | backward e _ ih =>
    rw [hb e (by simp)]
    apply Walk.backward
    rw [←ha e (by simp)]
    exact ih (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz]))

def upto : ℕ → Finset (List Dir)
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion (fun i => (upto n).image (List.cons i)))

theorem upto_spec (n : ℕ) (w : List Dir) : w∈upto n ↔ w.length≤n := by
  induction n generalizing w with
  | zero => cases w <;> simp [upto]
  | succ n ih => cases w <;> simp [upto,ih]

def endpointWords (n : ℕ) (x y : Point) :=
  (upto n).filter (fun w => finish x w=y)

theorem gibbs_bound (D : Finset Point) (x y : D) (K : ℝ) (hu : 0≤Real.tanh K) :
    let E := CoreBox105.induced D
    let f := CoreBox105.retract D x
    GraphSources105.gibbs E (fun e => f e.1) (fun e => f (tip e)) K (GraphSources105.ends x y) /
      GraphSources105.gibbs E (fun e => f e.1) (fun e => f (tip e)) K (fun _ => 0) ≤
    ∑ v∈endpointWords E.card x.val y.val,(Real.tanh K)^v.length := by
  classical
  let E := CoreBox105.induced D
  let f := CoreBox105.retract D x
  let Q := endpointWords E.card x.val y.val
  have bound := SourceTrail105.gibbs_upper (fun e : Edge => f e.1) (fun e => f (tip e)) E x y K hu
    (Q.image (edges x.val))
  apply le_trans (bound _) _
  · intro w walk nd sub
    have mem (e : Edge) (he : e∈w) := (CoreBox105.induced_spec D e).1 (sub (List.mem_toFinset.mpr he))
    have lifted := liftWalk walk Subtype.val (fun e he => CoreBox105.inside _ (mem e he).1)
      (fun e he => CoreBox105.inside _ (mem e he).2)
    obtain ⟨v,hv,fin⟩ := represents lifted
    apply Finset.mem_image.mpr
    refine ⟨v,Finset.mem_filter.mpr ⟨(upto_spec _ _).2 ?_,fin⟩,hv⟩
    have le := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd,← hv,length] at le
    exact le
  · rw [Finset.sum_image]
    · simp only [length,Q,E,le_refl]
    · intro v _ w _ h
      simpa only [recovers] using congrArg (read x.val) h

end WalkWords105



