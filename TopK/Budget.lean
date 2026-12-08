import TopK.State

namespace TopK

variable {α : Type} [DecidableEq α] [Fintype α]

namespace Budget

/-- The potential still needed to bring every wire to level three. -/
def fuel (p : State α) := p.roots.card + p.lights.card + p.live.card

private def count (p : State α) (k : ℕ) :=
  (Finset.univ.filter (fun i => p.w i ≤ k)).card

private def credit (v k : ℕ) := if v ≤ k then 1 else 0

private theorem count_split (p : State α) (j : α) (k : ℕ) :
    count p k = ((Finset.univ.erase j).filter (fun i => p.w i ≤ k)).card +
      credit (p.w j) k := by
  unfold count credit
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
  rw [Finset.filter_insert]
  by_cases h : p.w j ≤ k
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem]
    simp
  · simp [h]

private theorem count_turn {p q : State α} {g : Gate α} (t : Turn p g q) (k : ℕ) :
    count p k + credit (q.w g.lo) k = count q k + credit (p.w g.lo) k := by
  rw [count_split p g.lo, count_split q g.lo]
  have e : ((Finset.univ.erase g.lo).filter (fun i => p.w i ≤ k)) =
      ((Finset.univ.erase g.lo).filter (fun i => q.w i ≤ k)) := by
    ext i
    by_cases h : i = g.lo
    · simp [h]
    · simp [h, t.other h]
  rw [e]
  omega

private theorem count_one (p : State α) : count p 1 = p.roots.card := by
  have e : Finset.univ.filter (fun i => p.w i ≤ 1) = p.roots := by
    ext i
    simp only [State.roots, Finset.mem_filter, Finset.mem_univ, true_and]
    have := p.pos i
    omega
  exact congrArg Finset.card e

private theorem credit_total (v : ℕ) :
    level v + credit v 1 + credit v 2 + credit v 4 = 3 := by
  unfold level credit
  by_cases h₁ : v ≤ 1
  · simp [h₁, show v ≤ 2 by omega, show v ≤ 4 by omega]
  by_cases h₂ : v ≤ 2
  · simp [h₁, h₂, show v ≤ 4 by omega]
  by_cases h₄ : v ≤ 4 <;> simp [h₁, h₂, h₄]

theorem fuel_turn {p q : State α} {g : Gate α} (t : Turn p g q) :
    fuel p + level (p.w g.lo) = fuel q + level (q.w g.lo) := by
  have a := count_turn t 1
  have b := count_turn t 2
  have c := count_turn t 4
  rw [count_one, count_one] at a
  change p.lights.card + _ = q.lights.card + _ at b
  change p.live.card + _ = q.live.card + _ at c
  have := credit_total (p.w g.lo)
  have := credit_total (q.w g.lo)
  unfold fuel
  omega

theorem turn_le {p q : State α} {g : Gate α} (t : Turn p g q) :
    fuel p ≤ fuel q + 1 := by
  have e := fuel_turn t
  have a := t.order
  have b := t.sum
  have inc : level (q.w g.lo) ≤ level (p.w g.lo) + 1 := by
    unfold level
    split_ifs <;> omega
  omega

theorem lights_turn {p q : State α} {g : Gate α} (t : Turn p g q) :
    p.lights.card ≤ q.lights.card + 1 := by
  have e := count_turn t 2
  change p.lights.card + _ = q.lights.card + _ at e
  unfold credit at e
  split_ifs at e <;> omega

theorem roots_turn {p q : State α} {g : Gate α} (t : Turn p g q) :
    q.roots.card ≤ p.roots.card := by
  have e := count_turn t 1
  rw [count_one, count_one] at e
  have := t.lo
  unfold credit at e
  split_ifs at e <;> omega

theorem path_le {c : Bool} {p t : State α} {gs : List (Gate α)}
    (h : Path c p gs t) : fuel p ≤ gs.length + fuel t := by
  induction h with
  | nil => simp
  | cons step _ _ ih =>
    have := turn_le step
    simp only [List.length_cons]
    omega

theorem roots_path {c : Bool} {p t : State α} {gs : List (Gate α)}
    (h : Path c p gs t) : t.roots.card ≤ p.roots.card := by
  induction h with
  | nil => exact le_rfl
  | cons step _ _ ih => exact le_trans ih (roots_turn step)

theorem roots_sub (p : State α) : p.roots ⊆ p.lights := by
  intro i h
  simp only [State.roots, Finset.mem_filter, Finset.mem_univ, true_and] at h
  simp [State.lights, h]

theorem lights_sub (p : State α) : p.lights ⊆ p.live := by
  intro i h
  simp only [State.lights, State.live, Finset.mem_filter, Finset.mem_univ, true_and] at *
  omega

private def Stable (p : State α) := ∀ i, p.w i = 1 ∨ 4 ≤ p.w i

/-- With unit gain a gate cannot eliminate the last weight in {2,3}. -/
private theorem stable_turn {p q : State α} {g : Gate α} (t : Turn p g q)
    (gain : Gain p g q) (hq : Stable q) : Stable p ∧ p.lights = q.lights := by
  have a := hq g.lo
  have b := hq g.hi
  rw [t.hi] at b
  have := t.order
  have := t.sum
  have := p.pos g.lo
  have := t.lo
  have large : 4 ≤ p.w g.lo := by
    unfold Gain level at gain
    split_ifs at gain <;> omega
  constructor
  · intro i
    by_cases hi : i = g.lo
    · subst i
      exact Or.inr large
    · simpa [t.other hi] using hq i
  · ext i
    simp only [State.lights, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i = g.lo
    · subst i
      omega
    · rw [t.other hi]

private theorem stable_of_exact {c : Bool} {p t : State α} {gs : List (Gate α)}
    (h : Path c p gs t) (he : fuel p = gs.length + fuel t)
    (ht : Stable t) : Stable p ∧ p.lights = t.lights := by
  induction h with
  | nil => exact ⟨ht, rfl⟩
  | @cons p g q gs t step _ tail ih =>
    have := turn_le step
    have := path_le tail
    simp only [List.length_cons] at he
    obtain ⟨hq, eqt⟩ := ih (by omega) ht
    have gain : Gain p g q := by
      have := fuel_turn step
      unfold Gain
      omega
    obtain ⟨hp, epq⟩ := stable_turn step gain hq
    exact ⟨hp, epq.trans eqt⟩

/-- Four final roots force a waste in every suffix starting with more than four lights.
    Fewer final roots cost the same unit of slack in the terminal potential. -/
theorem suffix_bound {p t : State α} {gs : List (Gate α)} (h : Path false p gs t)
    (ht : t.live.card = 4) (hp : 4 < p.lights.card) : fuel p ≤ gs.length + 11 := by
  have a := Finset.card_le_card (roots_sub t)
  have b := Finset.card_le_card (lights_sub t)
  have e := path_le h
  have d : fuel t = t.roots.card + t.lights.card + t.live.card := rfl
  by_contra! hn
  have ee : fuel p = gs.length + fuel t := by omega
  have eqt : t.roots = t.live :=
    Finset.eq_of_subset_of_card_le ((roots_sub t).trans (lights_sub t)) (by omega)
  have stable : Stable t := by
    intro i
    by_cases hi : t.w i ≤ 4
    · have mem : i ∈ t.live := by simp [State.live, hi]
      rw [← eqt] at mem
      exact Or.inl (Finset.mem_filter.mp mem).2
    · right
      omega
  obtain ⟨_, eq⟩ := stable_of_exact h ee stable
  rw [eq] at hp
  omega

private theorem extract {a t : State α} {gs : List (Gate α)} (h : Path false a gs t)
    (ht : t.live.card = 4) (ha : 6 ≤ a.lights.card) (short : gs.length + 11 ≤ fuel a) :
    ∃ p pre post, Path true a pre p ∧ Path false p post t ∧ EndState t ∧
      p.lights.card = 6 ∧ 3 ≤ p.roots.card ∧
      post.length ≤ (p.roots.card+1)+(p.live.card-6) := by
  induction h with
  | nil p =>
    have := Finset.card_le_card (lights_sub p)
    omega
  | @cons a g q gs t step clean tail ih =>
    by_cases cut : a.lights.card = 6
    · have path := Path.cons step clean tail
      have := path_le path
      have := roots_path path
      have := Finset.card_le_card (roots_sub t)
      have := Finset.card_le_card (lights_sub t)
      have := Finset.card_le_card (lights_sub a)
      have et : fuel t = t.roots.card + t.lights.card + t.live.card := rfl
      have ea : fuel a = a.roots.card + a.lights.card + a.live.card := rfl
      have last : EndState t :=
        ⟨ht, Finset.eq_of_subset_of_card_le (lights_sub t) (by omega)⟩
      exact ⟨a, [], g::gs, Path.nil a, path, last, cut, by omega, by omega⟩
    · have := lights_turn step
      have hq : 6 ≤ q.lights.card := by omega
      have := suffix_bound tail ht (by omega)
      have := turn_le step
      simp only [List.length_cons] at short
      have gain : Gain a g q := by
        have := fuel_turn step
        unfold Gain
        omega
      obtain ⟨p, pre, post, before, after, rest⟩ := ih ht hq (by omega)
      exact ⟨p, g::pre, post, Path.cons step (fun _ => gain) before, after, rest⟩

end Budget

theorem cutBudget {a : State α} {gs : List (Gate α)} {t : State α}
    (start : ∀ i, a.w i = 1) (hn : 6 ≤ Fintype.card α)
    (h : Path false a gs t) (ht : t.live.card = 4)
    (short : gs.length < 3 * Fintype.card α - 10) :
    ∃ p pre post, Path true a pre p ∧ Path false p post t ∧ EndState t ∧
      p.lights.card = 6 ∧ 3 ≤ p.roots.card ∧
      post.length ≤ (p.roots.card+1)+(p.live.card-6) := by
  have hr : a.roots = Finset.univ := by ext i; simp [State.roots, start]
  have hl : a.lights = Finset.univ := by ext i; simp [State.lights, start]
  have hv : a.live = Finset.univ := by ext i; simp [State.live, start]
  apply Budget.extract h ht
  · simpa only [hl, Finset.card_univ] using hn
  · rw [Budget.fuel, hr, hl, hv, Finset.card_univ]
    omega

end TopK
