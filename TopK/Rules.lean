import TopK.State

namespace TopK
variable {α : Type} [DecidableEq α] [Fintype α]

def At (p : State α) (a x : α) := a ∈ p.val {x}
def Pair (p : State α) (d a : α) (s : Finset α) :=
  s.card = 2 ∧ d ∈ p.val s ∧ ∀ x ∈ s, At p a x
def Tag (p : State α) (d a : α) := ∃ s, Pair p d a s
def Wide (p : State α) (d a : α) :=
  ∀ x, At p a x → ∃ s, Pair p d a s ∧ x ∈ s
def Together (p : State α) (s : Finset α) :=
  ∃ r : Finset α, r.card ≤ 4 ∧ s ⊆ p.val r

/-- Properties imposed on a six-light cut by the available suffix budget. -/
structure Rules (p : State α) (a : α) : Prop where
  root : p.w a = 1
  protect : ∀ r : Finset α, r.card = 4 →
    (∀ i ∈ p.val r, p.w i = 4 → Together p {i,a}) → a ∈ p.val r
  narrow : ∀ d, p.w d = 2 → ¬ Wide p d a
  few : ∀ d x y, p.w d = 2 → x ≠ a → y ≠ a → x ≠ y →
    Tag p d x → Tag p d y → False
  only : p.roots.card = 4 → ∀ d x, p.w d = 2 → Tag p d x → x = a
  heavy : ∀ b h, p.w b = 1 → b ≠ a → p.w h = 3 →
    (∀ i, p.w i = 1 → Together p {a,b,h,i}) →
    (∀ d, p.w d = 2 → (Tag p d a ∨ Tag p d b) → Together p {a,b,h,d}) → False
  carrier : ∀ b c h, p.w b = 1 → b ≠ a → c ≠ a → c ≠ b → p.w h = 2 → Tag p h c →
    (∀ d, p.w d = 2 → d ≠ h → Tag p d a → Together p {a,b,h,d}) → False

end TopK
