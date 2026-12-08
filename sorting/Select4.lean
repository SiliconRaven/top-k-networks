import Std

namespace Select4

abbrev Wire := Fin 14
abbrev Gate := Wire × Wire

-- The normalized gate order returned by topfour.network(14).
def network : List Gate := [
  (3,4), (5,6), (0,2), (0,4), (0,5), (1,3), (1,5),
  (10,11), (12,13), (7,9), (7,11), (7,12), (8,10), (8,12),
  (5,9), (2,13), (4,11), (3,6), (9,13), (4,5), (2,11),
  (6,12), (2,3), (9,10), (5,6), (3,10), (6,9), (3,9),
  (12,13), (11,12), (10,11), (9,10)
]

def level (w : Wire → Nat) (g : Gate) (i : Wire) : Nat :=
  if i == g.1 || i == g.2 then max (w g.1) (w g.2) + 1 else w i

def depth : Nat :=
  let h := network.foldl level (fun _ => 0)
  (List.finRange 14).foldl (fun d i => max d (h i)) 0

theorem size_depth : network.length = 32 ∧ depth = 10 ∧
    network.all (fun g => decide (g.1 < g.2)) = true := by
  decide +kernel

def step (w : Wire → Bool) (g : Gate) (i : Wire) : Bool :=
  if i == g.1 then w g.1 && w g.2 else
  if i == g.2 then w g.1 || w g.2 else w i

def run (w : Wire → Bool) : Wire → Bool := network.foldl step w

def weight (w : Wire → Bool) : Nat :=
  ((w 0).toNat + (w 1).toNat + (w 2).toNat + (w 3).toNat +
   (w 4).toNat + (w 5).toNat + (w 6).toNat) +
  ((w 7).toNat + (w 8).toNat + (w 9).toNat + (w 10).toNat +
   (w 11).toNat + (w 12).toNat + (w 13).toNat)

def lastFour (w : Wire → Bool) : Nat :=
  (w 10).toNat + (w 11).toNat + (w 12).toNat + (w 13).toNat

private structure Summary where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool

private def count (s : Summary) : Nat :=
  s.a.toNat + s.b.toNat + s.c.toNat + s.d.toNat + s.e.toNat

private def valid (s : Summary) : Bool :=
  !s.d || s.e || (s.a && s.b) || (s.a && s.c) || (s.b && s.c)

private def cmp (a b : Bool) : Bool × Bool := (a && b, a || b)

private def half (w0 w1 w2 w3 w4 w5 w6 : Bool) : Summary :=
  let (w3, w4) := cmp w3 w4
  let (w5, w6) := cmp w5 w6
  let (w0, w2) := cmp w0 w2
  let (w0, w4) := cmp w0 w4
  let (_, w5) := cmp w0 w5
  let (w1, w3) := cmp w1 w3
  let (_, w5) := cmp w1 w5
  ⟨w2,w3,w4,w5,w6⟩

private def combine (s t : Summary) : Nat :=
  let ⟨w2,w3,w4,w5,w6⟩ := s
  let ⟨w9,w10,w11,w12,w13⟩ := t
  let (w5, w9) := cmp w5 w9
  let (w2, w13) := cmp w2 w13
  let (w4, w11) := cmp w4 w11
  let (w3, w6) := cmp w3 w6
  let (w9, w13) := cmp w9 w13
  let (_, w5) := cmp w4 w5
  let (w2, w11) := cmp w2 w11
  let (w6, w12) := cmp w6 w12
  let (_, w3) := cmp w2 w3
  let (w9, w10) := cmp w9 w10
  let (_, w6) := cmp w5 w6
  let (w3, w10) := cmp w3 w10
  let (_, w9) := cmp w6 w9
  let (_, w9) := cmp w3 w9
  let (w12, w13) := cmp w12 w13
  let (w11, w12) := cmp w11 w12
  let (w10, w11) := cmp w10 w11
  let (_, w10) := cmp w9 w10
  w10.toNat + w11.toNat + w12.toNat + w13.toNat

private theorem half_ok : ∀ a b c d e f g : Bool,
    valid (half a b c d e f g) = true ∧
    min 4 (count (half a b c d e f g)) =
      min 4 (a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem combine_ok (s t : Summary) : valid s = true → valid t = true →
    combine s t = min 4 (count s + count t) := by
  cases s; cases t; decide +kernel +revert

private theorem cap_add {a b c d : Nat} (h : min 4 a = min 4 c)
    (k : min 4 b = min 4 d) : min 4 (a+b) = min 4 (c+d) := by
  omega

theorem correct (w : Wire → Bool) :
    lastFour (run w) = min 4 (weight w) := by
  let s := half (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  let t := half (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13)
  obtain ⟨hs, a⟩ := half_ok (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  obtain ⟨ht, b⟩ := half_ok (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13)
  change combine s t = min 4 (weight w)
  rw [combine_ok s t hs ht]
  exact cap_add a b

-- Thresholding commutes with each gate for any total, transitive comparison.
section Ordered

variable {α : Type u} (le : α → α → Prop) [DecidableRel le]

def orderedStep (w : Wire → α) (g : Gate) (i : Wire) : α :=
  if le (w g.1) (w g.2) then w i else
  if i == g.1 then w g.2 else
  if i == g.2 then w g.1 else w i

def orderedRun (w : Wire → α) : Wire → α :=
  network.foldl (orderedStep le) w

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

-- At every threshold k, outputs 10 through 13 contain exactly as many
-- values at least k as the whole input, capped at four. Ties count.
theorem ordered_correct (k : α) (w : Wire → α) :
    lastFour (mark le k (orderedRun le w)) = min 4 (weight (mark le k w)) := by
  unfold orderedRun
  rw [run_mark le total trans]
  exact correct (mark le k w)

end Ordered

#print axioms size_depth
#print axioms correct
#print axioms ordered_correct

end Select4
