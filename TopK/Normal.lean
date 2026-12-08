import TopK.State
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Nat.Find

namespace TopK
open Finset

def initial (α : Type) [DecidableEq α] [Fintype α] : State α where
  val := id
  mono := monotone_id
  card _ := rfl
  w _ := 1
  pos _ := le_rfl
  bound _ := by decide
  below := by
    intro s i hi
    exact card_pos.mpr ⟨i, hi⟩
  witness := by
    intro i _
    exact ⟨{i}, card_singleton _, mem_singleton_self _⟩

variable {α : Type} [DecidableEq α] [Fintype α]

/-- The least weight illuminating a wire, capped at five. -/
private theorem makeState (f : Finset α → Finset α)
    (mono : Monotone f) (card : ∀ s, (f s).card = s.card) :
    ∃ q : State α, q.val = f := by
  classical
  let good (i : α) (k : Nat) := k = 5 ∨ ∃ s, s.card = k ∧ i ∈ f s
  have ex (i : α) : ∃ k, good i k := ⟨5, Or.inl rfl⟩
  let w (i : α) := Nat.find (ex i)
  have got (i : α) : good i (w i) := Nat.find_spec (ex i)
  have pos (i : α) : 1 ≤ w i := by
    rcases got i with e | ⟨s, e, h⟩
    · omega
    · have hp := card_pos.mpr (show (f s).Nonempty from ⟨i, h⟩)
      rw [card, e] at hp
      exact hp
  have bound (i : α) : w i ≤ 5 := Nat.find_min' (ex i) (Or.inl rfl)
  have below {s i} (hi : i ∈ f s) : w i ≤ s.card :=
    Nat.find_min' (ex i) (Or.inr ⟨s, rfl, hi⟩)
  have witness {i} (h : w i < 5) : ∃ s, s.card = w i ∧ i ∈ f s :=
    (got i).resolve_left (Nat.ne_of_lt h)
  exact ⟨⟨f, mono, card, w, pos, bound, @below, @witness⟩, rfl⟩

private theorem lower (q : State α) {i : α} {k : Nat} (cap : k ≤ 5)
    (all : ∀ s, i ∈ q.val s → k ≤ s.card) : k ≤ q.w i := by
  by_cases h : q.w i < 5
  · obtain ⟨s, he, hi⟩ := q.witness h
    exact he ▸ all s hi
  · omega

private theorem advance (p : State α) (g : Gate α) (order : p.w g.hi ≤ p.w g.lo) :
    ∃ q, Turn p g q := by
  obtain ⟨q, eq⟩ := makeState (fun s => step g (p.val s))
    ((step_mono g).comp p.mono) (fun s => (step_card g _).trans (p.card s))
  have val (s) : q.val s = step g (p.val s) := congrFun eq s
  have hi : q.w g.hi = p.w g.hi := by
    apply le_antisymm
    · apply lower p (q.bound _)
      intro s h
      apply q.below
      rw [val, mem_step_hi]
      exact Or.inr h
    · apply lower q (p.bound _)
      intro s h
      rw [val, mem_step_hi] at h
      exact h.elim (fun hh => order.trans (p.below hh)) (fun hh => p.below hh)
  have lo : p.w g.lo ≤ q.w g.lo := by
    apply lower q (p.bound _)
    intro s h
    rw [val, mem_step_lo] at h
    exact p.below h.1
  have sum : q.w g.lo ≤ p.w g.lo + p.w g.hi := by
    by_cases cap : p.w g.lo + p.w g.hi < 5
    · obtain ⟨s, hs, il⟩ := p.witness (i := g.lo) (by omega)
      obtain ⟨t, ht, ih⟩ := p.witness (i := g.hi) (by omega)
      have light : g.lo ∈ q.val (s ∪ t) := by
        rw [val, mem_step_lo]
        exact ⟨p.mono subset_union_left il, p.mono subset_union_right ih⟩
      rw [← hs, ← ht]
      exact (q.below light).trans (card_union_le s t)
    · exact (q.bound _).trans (by omega)
  refine ⟨q, val, order, hi, lo, sum, ?_⟩
  intro i il
  by_cases ih : i = g.hi
  · subst i
    exact hi
  have e (s) : i ∈ q.val s ↔ i ∈ p.val s := by
    rw [val, mem_step_other _ _ il ih]
  exact le_antisymm
    (lower p (q.bound i) (fun s h => q.below ((e s).mpr h)))
    (lower q (p.bound i) (fun s h => p.below ((e s).mp h)))

/-- Rename only the current gate's outputs, placing the OR on the lighter wire. -/
private theorem labels (p : State α) (g : Gate α) (σ : Equiv.Perm α) :
    ∃ τ : Equiv.Perm α, p.w (τ g.hi) ≤ p.w (τ g.lo) ∧
      ((τ g.lo = σ g.lo ∧ τ g.hi = σ g.hi) ∨ (τ g.lo = σ g.hi ∧ τ g.hi = σ g.lo)) ∧
      ∀ i, i ≠ g.lo → i ≠ g.hi → τ i = σ i := by
  by_cases h : p.w (σ g.hi) ≤ p.w (σ g.lo)
  · exact ⟨σ, h, Or.inl ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  let τ := (Equiv.swap g.lo g.hi).trans σ
  have el : τ g.lo = σ g.hi := by simp [τ]
  have eh : τ g.hi = σ g.lo := by simp [τ]
  refine ⟨τ, by rw [el, eh]; omega, Or.inr ⟨el, eh⟩, ?_⟩
  intro i il ih
  exact congrArg σ (Equiv.swap_apply_of_ne_of_ne il ih)

/-- Preserve the behavior on every input using one fixed renaming at each stage. -/
private theorem normalizeSuffix (gs : List (Gate α)) (p : State α) (σ : Equiv.Perm α)
    (f : Finset α → Finset α) (matchVal : ∀ s i, σ i ∈ p.val s ↔ i ∈ f s) :
    ∃ (ls : List (Gate α)) (t : State α) (τ : Equiv.Perm α),
      Path false p ls t ∧ ls.length = gs.length ∧
      ∀ s i, τ i ∈ t.val s ↔ i ∈ run gs (f s) := by
  induction gs generalizing p σ f with
  | nil => exact ⟨[], p, σ, Path.nil p, rfl, matchVal⟩
  | cons g gs ih =>
    obtain ⟨ρ, ord, pair, other⟩ := labels p g σ
    let b : Gate α := ⟨ρ g.lo, ρ g.hi, fun eq => g.ne (ρ.injective eq)⟩
    obtain ⟨q, turn⟩ := advance p b ord
    have next (s i) : ρ i ∈ q.val s ↔ i ∈ step g (f s) := by
      rw [turn.val]
      by_cases il : i = g.lo
      · subst i
        change b.lo ∈ step b (p.val s) ↔ _
        rw [mem_step_lo, mem_step_lo]
        change (ρ g.lo ∈ p.val s ∧ ρ g.hi ∈ p.val s) ↔ _
        rcases pair with ⟨el, eh⟩ | ⟨el, eh⟩
        · rw [el, eh, matchVal, matchVal]
        · rw [el, eh, matchVal, matchVal, and_comm]
      by_cases iu : i = g.hi
      · subst i
        change b.hi ∈ step b (p.val s) ↔ _
        rw [mem_step_hi, mem_step_hi]
        change (ρ g.lo ∈ p.val s ∨ ρ g.hi ∈ p.val s) ↔ _
        rcases pair with ⟨el, eh⟩ | ⟨el, eh⟩
        · rw [el, eh, matchVal, matchVal]
        · rw [el, eh, matchVal, matchVal, or_comm]
      have bl : ρ i ≠ b.lo := fun h => il (ρ.injective h)
      have bh : ρ i ≠ b.hi := fun h => iu (ρ.injective h)
      rw [mem_step_other _ _ bl bh, mem_step_other _ _ il iu, other i il iu, matchVal]
    obtain ⟨ls, t, τ, path, len, eq⟩ := ih q ρ (fun s => step g (f s)) next
    exact ⟨b :: ls, t, τ, Path.cons turn (by simp) path, by simp [len], eq⟩

theorem normalize (gs : List (Gate α)) (out : Finset α) (h : Selects gs out) :
    ∃ (ls : List (Gate α)) (t : State α),
      Path false (initial α) ls t ∧ ls.length = gs.length ∧ t.live.card = 4 := by
  obtain ⟨ls, t, τ, path, len, he⟩ :=
    normalizeSuffix gs (initial α) (Equiv.refl α) id (fun _ _ => Iff.rfl)
  have sub : t.live ⊆ out.image τ := by
    intro i hi
    have bw := (mem_filter.mp hi).2
    obtain ⟨s, hs, mem⟩ := t.witness (i := i) (by omega)
    have old : τ.symm i ∈ run gs s := (he s _).mp (by simpa using mem)
    exact mem_image.mpr ⟨τ.symm i, h.2 s (by omega) old, τ.apply_symm_apply i⟩
  have enough : t.val out ⊆ t.live := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (t.below hi).trans_eq h.1⟩
  have lower := card_le_card enough
  rw [t.card, h.1] at lower
  have upper := (card_le_card sub).trans card_image_le
  rw [h.1] at upper
  exact ⟨ls, t, path, len, le_antisymm upper lower⟩

#print axioms normalize
end TopK
