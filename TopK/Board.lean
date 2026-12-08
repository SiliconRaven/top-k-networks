import TopK.Cut

namespace TopK
variable {α : Type} [DecidableEq α] [Fintype α]

def Triple (a b c : α) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

structure Board (p : State α) (a b c u v w : α) : Prop where
  a1 : p.w a = 1
  b1 : p.w b = 1
  c1 : p.w c = 1
  u2 : p.w u = 2
  v2 : p.w v = 2
  w2 : p.w w = 2
  abc : Triple a b c
  uvw : Triple u v w

def Protected (p : State α) (a : α) : Prop :=
  ∀ r : Finset α, r.card = 4 →
    (∀ i ∈ p.val r, p.w i = 4 → Together p {i,a}) → a ∈ p.val r

def HeavyBan (p : State α) (a b : α) : Prop :=
  ∀ h, p.w h = 3 →
    (∀ i, p.w i = 1 → Together p {a,b,h,i}) →
    (∀ d, p.w d = 2 → (Tag p d a ∨ Tag p d b) → Together p {a,b,h,d}) → False

structure Constraints (p : State α) : Prop where
  same : ∀ {a b c u v w}, Board p a b c u v w →
    Tag p u a → Tag p v a → Tag p w a →
    Protected p a ∧ ¬Wide p u a ∧ HeavyBan p a b
  mixed : ∀ {a b c u v w}, Board p a b c u v w →
    Tag p u a → Tag p v a → Tag p w b →
    Protected p a ∧ ¬Wide p u a ∧ HeavyBan p a b ∧ HeavyBan p a c ∧
    ¬(Together p {a,c,w,u} ∧ Together p {a,c,w,v})
  diverse : ∀ {a b c u v w}, Board p a b c u v w →
    Tag p u a → Tag p v b → Tag p w c → False

end TopK
