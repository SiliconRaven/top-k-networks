import Std

namespace Top3

abbrev Wire := Fin 14
abbrev Gate := Wire × Wire

def layers : List (List Gate) := [
  [(0,1), (2,3), (4,5), (6,7), (8,9), (10,11), (12,13)],
  [(1,3), (5,7), (9,11), (0,2), (4,6), (8,10)],
  [(3,7), (11,13), (2,6), (10,12), (1,5)],
  [(7,13), (6,12), (5,9), (3,11)],
  [(9,12), (7,11)],
  [(11,12), (7,9)],
  [(9,11)]
]

theorem size_depth : layers.flatten.length = 27 ∧ layers.length = 7 ∧
    (layers.all fun l => decide ((l.flatMap fun g => [g.1, g.2]).Nodup)) = true := by
  decide

def step (w : Wire → Bool) (g : Gate) (i : Wire) : Bool :=
  if i == g.1 then w g.1 && w g.2 else
  if i == g.2 then w g.1 || w g.2 else w i

def run (w : Wire → Bool) : Wire → Bool := layers.flatten.foldl step w

def target (n : Nat) : Bool × Bool × Bool := (decide (1 ≤ n), decide (2 ≤ n), decide (3 ≤ n))

-- Champion and maximum loser in each of the first three rounds.
private structure Summary where
  win : Bool
  l1 : Bool
  l2 : Bool
  l3 : Bool

private def score (s : Summary) : Nat :=
  s.win.toNat + s.l1.toNat + s.l2.toNat + s.l3.toNat

private def valid (s : Summary) : Bool := s.win || !(s.l1 || s.l2 || s.l3)

private def left (a b c d e f g h : Bool) : Summary :=
  let ab := a || b
  let cd := c || d
  let ef := e || f
  let gh := g || h
  ⟨(ab || cd) || (ef || gh),
    ((a && b) || (c && d)) || ((e && f) || (g && h)),
    (ab && cd) || (ef && gh), (ab || cd) && (ef || gh)⟩

private def right (a b c d e f : Bool) : Summary :=
  let ab := a || b
  let cd := c || d
  let ef := e || f
  ⟨(ab || cd) || ef, ((a && b) || (c && d)) || (e && f),
    ab && cd, (ab || cd) && ef⟩

private def combine (s t : Summary) : Bool × Bool × Bool :=
  let l1 := s.l1 || t.l1
  let l2 := s.l2 || t.l2
  let l3 := s.l3 || t.l3
  let l4 := s.win && t.win
  let x := l4 || l3
  let y := l2 || l1
  (s.win || t.win, x || y, ((l4 && l3) || (l2 && l1)) || (x && y))

private theorem left_ok : ∀ a b c d e f g h : Bool,
    valid (left a b c d e f g h) = true ∧
    min 3 (score (left a b c d e f g h)) =
      min 3 (a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat+h.toNat) := by
  decide

private theorem right_ok : ∀ a b c d e f : Bool,
    valid (right a b c d e f) = true ∧
    min 3 (score (right a b c d e f)) =
      min 3 (a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat) := by
  decide

private theorem combine_ok (s t : Summary) : valid s = true → valid t = true →
    combine s t = target (score s + score t) := by
  cases s; cases t; decide +revert

def weight (w : Wire → Bool) : Nat :=
  ((w 0).toNat + (w 1).toNat + (w 2).toNat + (w 3).toNat +
   (w 4).toNat + (w 5).toNat + (w 6).toNat + (w 7).toNat) +
  ((w 8).toNat + (w 9).toNat + (w 10).toNat + (w 11).toNat +
   (w 12).toNat + (w 13).toNat)

private theorem target_add {a b c d : Nat} (h : min 3 a = min 3 c)
    (k : min 3 b = min 3 d) : target (a+b) = target (c+d) := by
  have eqn (n : Nat) (hn : n ≤ 3) : (n ≤ a+b) = (n ≤ c+d) := by
    apply propext
    omega
  simp only [target, eqn 1 (by decide), eqn 2 (by decide), eqn 3 (by decide)]

theorem correct (w : Wire → Bool) :
    (run w 13, run w 12, run w 11) = target (weight w) := by
  let s := left (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)
  let t := right (w 8) (w 9) (w 10) (w 11) (w 12) (w 13)
  obtain ⟨hs, a⟩ := left_ok (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)
  obtain ⟨ht, b⟩ := right_ok (w 8) (w 9) (w 10) (w 11) (w 12) (w 13)
  change combine s t = target (weight w)
  rw [combine_ok s t hs ht]
  exact target_add a b

-- Thresholding commutes with each gate for any total, transitive comparison.
section Ordered

variable {α : Type u} (le : α → α → Prop) [DecidableRel le]

def orderedStep (w : Wire → α) (g : Gate) (i : Wire) : α :=
  if le (w g.1) (w g.2) then w i else
  if i == g.1 then w g.2 else
  if i == g.2 then w g.1 else w i

def orderedRun (w : Wire → α) : Wire → α :=
  layers.flatten.foldl (orderedStep le) w

def mark (k : α) (w : Wire → α) (i : Wire) : Bool := decide (le k (w i))

variable (total : ∀ x y, le x y ∨ le y x)
         (trans : ∀ x y z, le x y → le y z → le x z)
include total trans

private theorem step_mark (k : α) (w : Wire → α) (g : Gate) :
    mark le k (orderedStep le w g) = step (mark le k w) g := by
  funext i
  have ht := total (w g.1) (w g.2)
  have hl := trans k (w g.1) (w g.2)
  have hr := trans k (w g.2) (w g.1)
  unfold mark orderedStep step
  grind

private theorem run_mark (k : α) (w : Wire → α) (gs : List Gate) :
    mark le k (gs.foldl (orderedStep le) w) = gs.foldl step (mark le k w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, step_mark le total trans]

-- For every threshold k the three outputs exceed or equal k precisely when
-- one, two, or three inputs respectively exceed or equal k. This counts ties.
theorem ordered_correct (k : α) (w : Wire → α) :
    (mark le k (orderedRun le w) 13, mark le k (orderedRun le w) 12,
     mark le k (orderedRun le w) 11) = target (weight (mark le k w)) := by
  unfold orderedRun
  rw [run_mark le total trans]
  exact correct (mark le k w)

end Ordered

#print axioms size_depth
#print axioms correct
#print axioms ordered_correct

end Top3
