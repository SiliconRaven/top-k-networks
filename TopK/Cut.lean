import TopK.Rules

namespace TopK
variable {α : Type} [DecidableEq α] [Fintype α]

def CanPack (p : State α) (budget : ℕ) (keep req : Finset α) : Prop :=
  ∃ (gs : List (Gate α)) (out : Finset α), gs.length ≤ budget ∧ out.card ≤ 4 ∧
    ∀ s : Finset α, req ⊆ s → s ⊆ keep → Together p s → run gs s ⊆ out

structure Cut (p : State α) : Prop where
  six : p.lights.card = 6
  pack : CanPack p (p.roots.card + 1) p.lights ∅
  extra : ∀ i, p.w i = 3 → CanPack p (p.roots.card + 2) (insert i p.lights) ∅
  save : ∀ a, p.w a = 1 → ∀ r : Finset α, r.card = 4 → a ∉ p.val r →
    (∀ i ∈ p.val r, p.w i = 4 → Together p {i,a}) →
    CanPack p p.roots.card p.lights {a}

end TopK
