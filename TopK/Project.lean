import TopK.State

namespace TopK
variable {α : Type} [DecidableEq α]

private def relabel (e : Equiv.Perm α) (g : Gate α) : Gate α :=
  ⟨e g.lo, e g.hi, e.injective.ne g.ne⟩

private theorem map_step (e : Equiv.Perm α) (g : Gate α) (s : Finset α) :
    (step g s).map e.toEmbedding = step (relabel e g) (s.map e.toEmbedding) := by
  unfold step relabel
  split <;> simp_all

private theorem map_run (e : Equiv.Perm α) (gs : List (Gate α)) (s : Finset α) :
    (run gs s).map e.toEmbedding = run (gs.map (relabel e)) (s.map e.toEmbedding) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons, run_cons, run_cons, ih, map_step]

private theorem swap_step (g : Gate α) (s : Finset α) (h : g.lo ∈ s ∨ g.hi ∉ s) :
    (step g s).map (Equiv.swap g.lo g.hi).toEmbedding = s := by
  ext i
  by_cases hl : i = g.lo
  · subst i
    simp
    tauto
  by_cases hh : i = g.hi
  · subst i
    simp
    tauto
  simp [Equiv.swap_apply_of_ne_of_ne hl hh, mem_step_other _ _ hl hh]

-- Remove a gate with a fixed input on the class of masks being tested.
private theorem bypass (g : Gate α) (ls : List (Gate α)) (out : Finset α)
    (test : Finset α → Prop)
    (fix : (∀ s, test s → g.lo ∉ s ∨ g.hi ∈ s) ∨ (∀ s, test s → g.lo ∈ s ∨ g.hi ∉ s)) :
    ∃ ms : List (Gate α), ∃ dst : Finset α,
      ms.length = ls.length ∧ dst.card = out.card ∧
      ∀ s, test s → run ls (step g s) ⊆ out → run ms s ⊆ dst := by
  rcases fix with h | h
  · refine ⟨ls, out, rfl, rfl, ?_⟩
    intro s hs
    rcases h s hs with hh | hh <;> simp [step, hh]
  · let e := Equiv.swap g.lo g.hi
    refine ⟨ls.map (relabel e), out.map e.toEmbedding, by simp, by simp, ?_⟩
    intro s hs hp
    rw [← swap_step g s (h s hs), ← map_run]
    exact Finset.map_subset_map.mpr hp

variable [Fintype α] {p q t : State α} {gs : List (Gate α)} {g : Gate α}
variable {keep : Finset α} {clean : Bool}

private theorem turn_keep (h : Turn p g q) (hk : p.lights ⊆ keep) :
    q.lights ⊆ step g keep := by
  intro i hi
  have hw : q.w i ≤ 2 := by simpa using hi
  by_cases hl : i = g.lo
  · subst i
    have hl := h.lo.trans hw
    have hh := h.order.trans hl
    exact (mem_step_lo _ _).mpr ⟨hk (by simpa using hl), hk (by simpa using hh)⟩
  have hm : i ∈ keep := hk (by simpa [h.other hl] using hw)
  by_cases hh : i = g.hi
  · subst i
    exact (mem_step_hi _ _).mpr (.inr hm)
  exact (mem_step_other _ _ hl hh).mpr hm

private def opposite (g : Gate α) : Gate α := ⟨g.hi, g.lo, g.ne.symm⟩

-- A lost live mark must be on the AND output and that output has died.
private theorem mark_loss (h : Turn p g q) (keep : Finset α) :
    (p.live \ keep).card ≤ (q.live \ step g keep).card + 1 ∧
    (q.w g.lo ≤ 4 ∨ (g.lo ∈ keep ∧ g.hi ∈ keep) →
      (p.live \ keep).card ≤ (q.live \ step g keep).card) := by
  let S := step (opposite g) (p.live \ keep)
  have equal : S.card = (p.live \ keep).card := step_card _ _
  have other {i : α} (hl : i ≠ g.lo) (hi : i ∈ S) :
      i ∈ q.live \ step g keep := by
    by_cases hh : i = g.hi
    · subst i
      have hm := (mem_step_lo (opposite g) _).1 hi
      simp only [opposite, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and] at hm
      simp [h.hi, hm.1.1, hm.1.2, hm.2.2]
    have hm := (mem_step_other (opposite g) _ hh hl).1 hi
    simpa [h.other hl, mem_step_other _ _ hl hh] using hm
  constructor
  · have hs : S.erase g.lo ⊆ q.live \ step g keep := by
      intro i hi
      obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hi
      exact other hn hm
    have := Finset.card_le_card hs
    have := Finset.pred_card_le_card_erase (s := S) (a := g.lo)
    omega
  intro cond
  rw [← equal]
  apply Finset.card_le_card
  intro i hi
  by_cases hl : i = g.lo
  · subst i
    have hm := (mem_step_hi (opposite g) _).1 hi
    simp only [opposite, Finset.mem_sdiff] at hm
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, mem_step_lo]
    tauto
  exact other hl hi

private theorem lift_mask (h : Turn p g q) {s : Finset α}
    (hs : ∃ r, r.card ≤ 4 ∧ s ⊆ p.val r) :
    ∃ r, r.card ≤ 4 ∧ step g s ⊆ q.val r := by
  obtain ⟨r, hr, hs⟩ := hs
  exact ⟨r, hr, by rw [h.val]; exact step_mono _ hs⟩

omit [Fintype α] in
private theorem bypass_marked (g : Gate α) (ls : List (Gate α)) (out keep : Finset α)
    (miss : ¬ (g.lo ∈ keep ∧ g.hi ∈ keep)) :
    ∃ ms : List (Gate α), ∃ dst : Finset α,
      ms.length = ls.length ∧ dst.card = out.card ∧
      ∀ s ⊆ keep, run ls (step g s) ⊆ out → run ms s ⊆ dst := by
  apply bypass g ls out (· ⊆ keep)
  by_cases hl : g.lo ∈ keep
  · exact .inr (fun _ hs => .inr fun h => miss ⟨hl, hs h⟩)
  exact .inl (fun _ hs => .inl fun h => hl (hs h))

theorem project (h : Path clean p gs t) (ht : EndState t) (hk : p.lights ⊆ keep) :
    ∃ ls : List (Gate α), ∃ out : Finset α,
      ls.length + (p.live \ keep).card ≤ gs.length ∧ out.card ≤ 4 ∧
      ∀ s ⊆ keep, (∃ r, r.card ≤ 4 ∧ s ⊆ p.val r) → run ls s ⊆ out := by
  induction h generalizing keep with
  | nil p =>
    rw [ht.2] at hk
    refine ⟨[], p.live, by simp [Finset.sdiff_eq_empty_iff_subset.mpr hk], ht.1.le, ?_⟩
    rintro s _ ⟨r, hr, hs⟩ i hi
    simpa using (p.below (hs hi)).trans hr
  | @cons p g q gs t turn _ _ ih =>
    obtain ⟨ls, out, size, hc, ok⟩ := ih ht (turn_keep turn hk)
    have hloss := mark_loss turn keep
    by_cases inside : g.lo ∈ keep ∧ g.hi ∈ keep
    · have := hloss.2 (.inr inside)
      refine ⟨g::ls, out, by simp only [List.length_cons]; omega, hc, ?_⟩
      exact fun s hs hr => ok _ (step_mono _ hs) (lift_mask turn hr)
    obtain ⟨ms, dst, len, card, hb⟩ := bypass_marked g ls out keep inside
    refine ⟨ms, dst, by simp only [List.length_cons]; omega, card.trans_le hc, ?_⟩
    exact fun s hs hr => hb s hs (ok _ (step_mono _ hs) (lift_mask turn hr))

variable {z : α} {r : Finset α}

omit [Fintype α] in
private theorem survives (hl : z ≠ g.lo) {s : Finset α} (hs : z ∈ s) :
    z ∈ step g s := by
  by_cases hh : z = g.hi
  · subst z
    exact (mem_step_hi _ _).mpr (.inr hs)
  exact (mem_step_other _ _ hl hh).mpr hs

-- If a projected gate does not contact z, and every omitted gate kills its
-- AND output, the dark root and the co-lighting witnesses persist.
private theorem protected_turn (h : Turn p g q) (hk : p.lights ⊆ keep)
    (hz : p.w z = 1) (hr : r.card = 4) (dark : z ∉ p.val r)
    (both : ∀ i ∉ keep, i ∈ p.val r → p.w i = 4 →
      ∃ u, u.card ≤ 4 ∧ i ∈ p.val u ∧ z ∈ p.val u)
    (safe : (g.lo ∈ keep ∧ g.hi ∈ keep ∧ z ≠ g.lo ∧ z ≠ g.hi) ∨
      (¬(g.lo ∈ keep ∧ g.hi ∈ keep) ∧ q.w g.lo = 5)) :
    z ≠ g.lo ∧ q.w z = 1 ∧ z ∉ q.val r ∧
    (∀ i ∉ step g keep, i ∈ q.val r → q.w i = 4 →
      ∃ u, u.card ≤ 4 ∧ i ∈ q.val u ∧ z ∈ q.val u) := by
  have kept : z ∈ keep := hk (by simp [hz])
  have zlo : z ≠ g.lo := by
    rcases safe with ok | ⟨hn, _⟩
    · exact ok.2.2.1
    intro he
    subst z
    have := h.order
    have hh : p.w g.hi ≤ 2 := by omega
    exact hn ⟨kept, hk (by simpa using hh)⟩
  refine ⟨zlo, (h.other zlo).trans hz, ?_, ?_⟩
  · intro lit
    rw [h.val] at lit
    by_cases zh : z = g.hi
    · subst z
      have l := ((mem_step_hi g _).mp lit).resolve_right dark
      rcases safe with ok | ⟨hn, dead⟩
      · exact ok.2.2.2 rfl
      have hm : g.lo ∉ keep := fun hl => hn ⟨hl, kept⟩
      have hw : p.w g.lo = 4 := by
        have := h.sum
        have := p.below l
        omega
      obtain ⟨u, hu, hu₁, hu₂⟩ := both _ hm l hw
      have and_lit : g.lo ∈ q.val u := by rw [h.val, mem_step_lo]; exact ⟨hu₁, hu₂⟩
      have := q.below and_lit
      omega
    exact dark ((mem_step_other _ _ zlo zh).mp lit)
  intro i hm lit hw
  by_cases il : i = g.lo
  · subst i
    rcases safe with ⟨h₁, h₂, _⟩ | ⟨_, dead⟩
    · exact (hm ((mem_step_lo _ _).mpr ⟨h₁,h₂⟩)).elim
    omega
  by_cases ih : i = g.hi
  · subst i
    rw [h.val, mem_step_hi] at lit
    rw [mem_step_hi, not_or] at hm
    have wh : p.w g.hi = 4 := h.hi.symm.trans hw
    obtain ⟨u, hu, hu₁, hu₂⟩ :
        ∃ u, u.card ≤ 4 ∧ (g.lo ∈ p.val u ∨ g.hi ∈ p.val u) ∧ z ∈ p.val u := by
      rcases lit with l | l
      · have wl : p.w g.lo = 4 := by
          have := h.order
          have := p.below l
          omega
        obtain ⟨u, h₁, h₂, h₃⟩ := both _ hm.1 l wl
        exact ⟨u,h₁,.inl h₂,h₃⟩
      obtain ⟨u, h₁, h₂, h₃⟩ := both _ hm.2 l wh
      exact ⟨u,h₁,.inr h₂,h₃⟩
    exact ⟨u,hu, by rw [h.val, mem_step_hi]; exact hu₁, by rw [h.val]; exact survives zlo hu₂⟩
  rw [mem_step_other _ _ il ih] at hm
  rw [h.val, mem_step_other _ _ il ih] at lit
  rw [h.other il] at hw
  obtain ⟨u, hu, hi, hz'⟩ := both i hm lit hw
  refine ⟨u, hu, ?_⟩
  rw [h.val]
  exact ⟨survives il hi, survives zlo hz'⟩

-- A dark root on a quartet must eventually light. Either this costs a
-- comparator in the projection (fixed on tests lighting z), or some
-- omitted comparator fails to kill a live mark. Both save an extra gate.
theorem project_protected (h : Path clean p gs t) (ht : EndState t) (hk : p.lights ⊆ keep)
    (hz : p.w z = 1) (hr : r.card = 4) (dark : z ∉ p.val r)
    (both : ∀ i ∉ keep, i ∈ p.val r → p.w i = 4 →
      ∃ u, u.card ≤ 4 ∧ i ∈ p.val u ∧ z ∈ p.val u) :
    ∃ ls : List (Gate α), ∃ out : Finset α,
      ls.length + (p.live \ keep).card < gs.length ∧ out.card ≤ 4 ∧
      ∀ s ⊆ keep, z ∈ s → (∃ u, u.card ≤ 4 ∧ s ⊆ p.val u) → run ls s ⊆ out := by
  induction h generalizing keep with
  | nil p =>
    have hall : p.val r ⊆ p.live := by
      intro i hi
      simpa [hr] using p.below hi
    have he := Finset.eq_of_subset_of_card_le hall (by rw [ht.1, p.card, hr])
    rw [he] at dark
    exact (dark (by simp [hz])).elim
  | @cons p g q gs t turn _ tail ih =>
    have hloss := mark_loss turn keep
    have hkeep := turn_keep turn hk
    by_cases inside : g.lo ∈ keep ∧ g.hi ∈ keep
    · have := hloss.2 (.inr inside)
      by_cases touches : z = g.lo ∨ z = g.hi
      · obtain ⟨ls, out, size, hc, ok⟩ := project tail ht hkeep
        obtain ⟨ms, dst, len, card, hb⟩ := bypass g ls out (z ∈ ·) (by
          rcases touches with hl | hh
          · exact .inr (fun _ hs => .inl (hl ▸ hs))
          exact .inl (fun _ hs => .inr (hh ▸ hs)))
        refine ⟨ms, dst, by simp only [List.length_cons]; omega, card.trans_le hc, ?_⟩
        exact fun s hs hzs hu => hb s hzs (ok _ (step_mono _ hs) (lift_mask turn hu))
      obtain ⟨hl, hz', hd, hw⟩ := protected_turn turn hk hz hr dark both
        (.inl ⟨inside.1,inside.2,not_or.mp touches⟩)
      obtain ⟨ls, out, size, hc, ok⟩ := ih ht hkeep hz' hd hw
      refine ⟨g::ls, out, by simp only [List.length_cons]; omega, hc, ?_⟩
      exact fun s hs hzs hu => ok _ (step_mono _ hs) (survives hl hzs) (lift_mask turn hu)
    by_cases dead : q.w g.lo = 5
    · obtain ⟨hl, hz', hd, hw⟩ := protected_turn turn hk hz hr dark both (.inr ⟨inside,dead⟩)
      obtain ⟨ls, out, size, hc, ok⟩ := ih ht hkeep hz' hd hw
      obtain ⟨ms, dst, len, card, hb⟩ := bypass_marked g ls out keep inside
      refine ⟨ms, dst, by simp only [List.length_cons]; omega, card.trans_le hc, ?_⟩
      exact fun s hs hzs hu => hb s hs
        (ok _ (step_mono _ hs) (survives hl hzs) (lift_mask turn hu))
    have := hloss.2 (.inl (by have := q.bound g.lo; omega))
    obtain ⟨ls, out, size, hc, ok⟩ := project tail ht hkeep
    obtain ⟨ms, dst, len, card, hb⟩ := bypass_marked g ls out keep inside
    refine ⟨ms, dst, by simp only [List.length_cons]; omega, card.trans_le hc, ?_⟩
    exact fun s hs _ hu => hb s hs (ok _ (step_mono _ hs) (lift_mask turn hu))

end TopK
