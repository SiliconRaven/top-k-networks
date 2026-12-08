import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset

namespace TopK

structure Gate (α : Type) where
  lo : α
  hi : α
  ne : lo ≠ hi

variable {α : Type} [DecidableEq α]

def step (g : Gate α) (s : Finset α) : Finset α :=
  if g.lo ∈ s ∧ g.hi ∉ s then insert g.hi (s.erase g.lo) else s

def run (gs : List (Gate α)) (s : Finset α) : Finset α :=
  gs.foldl (fun z g => step g z) s

def Selects (gs : List (Gate α)) (out : Finset α) : Prop :=
  out.card = 4 ∧ ∀ s : Finset α, s.card ≤ 4 → run gs s ⊆ out

@[simp] theorem run_nil (s : Finset α) : run [] s = s := rfl
@[simp] theorem run_cons (g : Gate α) (gs : List (Gate α)) (s : Finset α) :
    run (g :: gs) s = run gs (step g s) := rfl
@[simp] theorem run_append (as bs : List (Gate α)) (s : Finset α) :
    run (as ++ bs) s = run bs (run as s) := List.foldl_append

@[simp] theorem mem_step_hi (g : Gate α) (s : Finset α) :
    g.hi ∈ step g s ↔ g.lo ∈ s ∨ g.hi ∈ s := by
  unfold step
  split <;> simp_all

@[simp] theorem mem_step_lo (g : Gate α) (s : Finset α) :
    g.lo ∈ step g s ↔ g.lo ∈ s ∧ g.hi ∈ s := by
  unfold step
  split <;> simp_all [g.ne]

theorem mem_step_other (g : Gate α) (s : Finset α) {x : α} (hl : x ≠ g.lo)
    (hh : x ≠ g.hi) : x ∈ step g s ↔ x ∈ s := by
  unfold step
  split <;> simp [hl, hh]

theorem step_mono (g : Gate α) : Monotone (step g) := by
  intro a b hab i hi
  by_cases hl : i = g.lo
  · subst i
    exact (mem_step_lo _ _).2 (((mem_step_lo _ _).1 hi).imp (fun h => hab h) (fun h => hab h))
  by_cases hh : i = g.hi
  · subst i
    exact (mem_step_hi _ _).2 (((mem_step_hi _ _).1 hi).imp (fun h => hab h) (fun h => hab h))
  exact (mem_step_other _ _ hl hh).2 (hab ((mem_step_other _ _ hl hh).1 hi))

@[simp] theorem step_card (g : Gate α) (s : Finset α) : (step g s).card = s.card := by
  unfold step
  split
  · rename_i h
    rw [Finset.card_insert_of_notMem (by simp [h.2])]
    exact Finset.card_erase_add_one h.1
  · rfl

theorem run_mono (gs : List (Gate α)) : Monotone (run gs) := by
  induction gs with
  | nil => exact monotone_id
  | cons g gs ih => exact ih.comp (step_mono g)

@[simp] theorem run_card (gs : List (Gate α)) (s : Finset α) : (run gs s).card = s.card := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => simp [ih]

end TopK
