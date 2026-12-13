import Corner180Local
namespace Corner180
noncomputable section

structure Control (f : ℝ → ℝ) : Prop where
  range : ∀ x≤cap, 0≤f x ∧ f x≤1/128
  order : ∀ x y, x≤y → y≤cap → f x≤f y
  lip : ∀ x y, x≤y → y≤cap → f y-f x≤(y-x)/128

variable {f : ℝ → ℝ} {a : ℝ}

theorem fixed (ctrl : Control f) (small : a+1/128≤cap) :
    ∃! x : ℝ, x≤cap ∧ x=a+f x := by
  let S := {x : ℝ | x≤cap ∧ x≤a+f x}
  have ac : a≤cap := by linarith
  have ne : S.Nonempty := ⟨a,ac,le_add_of_nonneg_right (ctrl.range a ac).1⟩
  have bd : BddAbove S := ⟨cap,fun _ hx => hx.1⟩
  let h := sSup S
  have ch : h≤cap := csSup_le ne (fun _ hx => hx.1)
  have post : h≤a+f h := by
    apply csSup_le ne
    intro x hx
    exact hx.2.trans (add_le_add_left (ctrl.order x h (le_csSup bd hx) ch) a)
  have c : a+f h≤cap := by linarith [(ctrl.range h ch).2]
  have pre : a+f h≤h :=
    le_csSup bd (show a+f h ∈ S from ⟨c,add_le_add_left (ctrl.order h _ post c) a⟩)
  refine ⟨h,⟨ch,le_antisymm post pre⟩,?_⟩
  rintro x ⟨cx,ex⟩
  rcases le_total x h with le|ge
  · linarith [ctrl.lip x h le ch]
  · linarith [ctrl.lip h x ge cx]

def steps (a : ℝ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => a+f (steps a f n)

theorem error {g : ℝ → ℝ} {h b D E : ℝ}
    (ctrl : Control f) (ch : h≤cap) (eq : h=a+f h)
    (small : b+1/128≤cap) (start : 0≤b-a) (cost : b-a≤D)
    (nn : 0≤E) (approx : ∀ x≤cap, g x≤f x ∧ f x-g x≤E) (n : ℕ) :
    steps b g n≤cap ∧
    steps b g n-h ≤ (128/127)*D ∧
    h-steps b g n ≤ (128/127)*E+(1/128)^(n+1) := by
  induction n with
  | zero =>
    rw [steps,pow_one]
    obtain ⟨u,v⟩ := ctrl.range h ch
    exact ⟨by linarith,by linarith,by linarith⟩
  | succ n ih =>
    obtain ⟨cx,hi,lo⟩ := ih
    obtain ⟨gu,gl⟩ := approx _ cx
    rw [steps,pow_succ _ (n+1)]
    refine ⟨by linarith [(ctrl.range _ cx).2],?_,?_⟩
    · rcases le_total (steps b g n) h with i|i
      · linarith [ctrl.order _ _ i ch]
      · linarith [ctrl.lip _ _ i cx]
    · rcases le_total (steps b g n) h with i|i
      · linarith [ctrl.lip _ _ i ch]
      · linarith [ctrl.order _ _ i cx,show (0:ℝ) ≤ (1/128)^(n+1) by positivity]

#print axioms fixed
#print axioms error
end
end Corner180
