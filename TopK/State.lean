import TopK.Basic

namespace TopK
variable {α : Type} [DecidableEq α] [Fintype α]

def level (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else if k ≤ 2 then 1 else if k ≤ 4 then 2 else 3

structure State (α : Type) [DecidableEq α] [Fintype α] where
  val : Finset α → Finset α
  mono : Monotone val
  card : ∀ s, (val s).card = s.card
  w : α → ℕ
  pos : ∀ i, 1 ≤ w i
  bound : ∀ i, w i ≤ 5
  below : ∀ {s i}, i ∈ val s → w i ≤ s.card
  witness : ∀ {i}, w i < 5 → ∃ s, s.card = w i ∧ i ∈ val s

abbrev State.roots (p : State α) := Finset.univ.filter (fun i => p.w i = 1)
abbrev State.lights (p : State α) := Finset.univ.filter (fun i => p.w i ≤ 2)
abbrev State.live (p : State α) := Finset.univ.filter (fun i => p.w i ≤ 4)

structure Turn (p : State α) (g : Gate α) (q : State α) : Prop where
  val : ∀ s, q.val s = step g (p.val s)
  order : p.w g.hi ≤ p.w g.lo
  hi : q.w g.hi = p.w g.hi
  lo : p.w g.lo ≤ q.w g.lo
  sum : q.w g.lo ≤ p.w g.lo + p.w g.hi
  other : ∀ {i}, i ≠ g.lo → q.w i = p.w i

def Gain (p : State α) (g : Gate α) (q : State α) : Prop :=
  level (q.w g.lo) = level (p.w g.lo) + 1

inductive Path (clean : Bool) : State α → List (Gate α) → State α → Prop where
  | nil (p) : Path clean p [] p
  | cons {p g q gs t} (step : Turn p g q) (gain : clean = true → Gain p g q)
      (tail : Path clean q gs t) : Path clean p (g::gs) t

def EndState (p : State α) : Prop := p.live.card = 4 ∧ p.lights = p.live

end TopK
