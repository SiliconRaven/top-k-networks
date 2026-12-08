import TopK.State

namespace TopK
variable {α : Type} [DecidableEq α] [Fintype α]
variable {p q r t : State α} {gs as : List (Gate α)} {g : Gate α} {c : Bool}

theorem Turn.inc (h : Turn p g q) (i : α) : p.w i ≤ q.w i := by
  by_cases e : i = g.lo
  · subst i; exact h.lo
  · rw [h.other e]

theorem Path.inc (h : Path c p gs q) (i : α) : p.w i ≤ q.w i := by
  induction h with
  | nil => rfl
  | cons h _ _ ih => exact (h.inc i).trans ih

theorem Path.join (h : Path c p gs q) (k : Path c q as r) :
    Path c p (gs ++ as) r := by
  induction h with
  | nil => exact k
  | cons h a b ih => exact .cons h a (ih k)

theorem Turn.merge (h : Turn p g q) (ok : Gain p g q) (l : p.w g.lo = 1) :
    p.w g.hi = 1 ∧ q.w g.lo = 2 ∧ p.roots = insert g.lo q.roots := by
  have ho := h.order
  have hr := p.pos g.hi
  have hi : p.w g.hi = 1 := by omega
  have lo : q.w g.lo = 2 := by
    have t := h.sum
    unfold Gain level at ok
    split_ifs at ok <;> omega
  refine ⟨hi, lo, ?_⟩
  ext i
  by_cases e : i = g.lo
  · simp [State.roots, e, l]
  · simp [State.roots, e, h.other e]

theorem Turn.sameRoots (h : Turn p g q) (l : p.w g.lo ≠ 1) : p.roots = q.roots := by
  ext i
  by_cases e : i = g.lo
  · have hp := p.pos g.lo
    have lo := h.lo
    have ll : q.w g.lo ≠ 1 := by omega
    simp [State.roots, e, l, ll]
  · simp [State.roots, h.other e]

theorem Path.rootsSub (h : Path c p gs q) : q.roots ⊆ p.roots := by
  intro i hi
  simp only [State.roots, Finset.mem_filter, Finset.mem_univ, true_and] at *
  have a := h.inc i
  have b := p.pos i
  omega

theorem Path.lastMerge (h : Path true p gs t) (ne : p.roots ≠ t.roots) :
    ∃ (u v : State α) (pre post : List (Gate α)) (g : Gate α),
      Path true p pre u ∧ Turn u g v ∧ Gain u g v ∧ u.w g.lo = 1 ∧
      Path true v post t ∧ v.roots = t.roots := by
  induction h with
  | nil => exact (ne rfl).elim
  | @cons p g q gs t tr ok tl ih =>
    by_cases e : q.roots = t.roots
    · have hl : p.w g.lo = 1 := by
        by_contra hh
        exact ne ((tr.sameRoots hh).trans e)
      exact ⟨p,q,[],gs,g,.nil _,tr,ok rfl,hl,tl,e⟩
    · obtain ⟨u,v,pre,post,g',h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih e
      exact ⟨u,v,g::pre,post,g',.cons tr ok h₁,h₂,h₃,h₄,h₅,h₆⟩

end TopK
