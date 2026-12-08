import Std

namespace TopFour

def count (a b c d e : Bool) : Nat :=
  a.toNat + b.toNat + c.toNat + d.toNat + e.toNat

def valid (a b c d e : Bool) : Bool :=
  !d || e || (a && b) || (b && c) || (c && a)

private def cmp (a b : Bool) : Bool × Bool := (a && b, a || b)

def mergeOK (a b c d e f g h i j : Bool) : Bool :=
  let prev := count a b c d e + count f g h i j
  if prev > 4 || !(valid a b c d e && valid f g h i j) then true else
  let (f, d) := cmp f d
  let (j, a) := cmp j a
  let (c, h) := cmp c h
  let (e, b) := cmp e b
  let (a, d) := cmp a d
  let (f, c) := cmp f c
  let (j, h) := cmp j h
  let (b, i) := cmp b i
  let (e, j) := cmp e j
  let (g, a) := cmp g a
  let (b, c) := cmp b c
  let (a, j) := cmp a j
  let (g, c) := cmp g c
  let (a, c) := cmp a c
  valid d i j c h && count d i j c h == prev && !a && !b && !e && !f && !g

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem merge_checked : ∀ (a b c d e f g h i j : Bool), mergeOK a b c d e f g h i j = true := by
  decide +kernel

#print axioms merge_checked

def sixOK (x a b c d e : Bool) : Bool :=
  let prev := count a b c d e + x.toNat
  if prev > 4 then true else
  let (d, e) := cmp d e
  let (x, a) := cmp x a
  let (x, b) := cmp x b
  let (x, d) := cmp x d
  valid a b c d e && count a b c d e == prev && !x

def addOK (a b c d e f g : Bool) : Bool :=
  let prev := count a b c d e + f.toNat + g.toNat
  if prev > 4 || !(valid a b c d e) then true else
  let (f, g) := cmp f g
  let (a, c) := cmp a c
  let (a, e) := cmp a e
  let (a, f) := cmp a f
  let (b, d) := cmp b d
  let (b, f) := cmp b f
  valid c d e f g && count c d e f g == prev && !a && !b

def finishOK (a b c d e : Bool) : Bool :=
  let prev := count a b c d e
  if prev > 4 then true else
  let (a, b) := cmp a b
  let (a, e) := cmp a e
  let (a, c) := cmp a c
  let (a, d) := cmp a d
  !a && count false b c d e == prev

theorem five_checked : ∀ (a b c d e : Bool),
    valid a b c (d && e) (d || e) = true ∧
    count a b c (d && e) (d || e) = count a b c d e := by
  decide +kernel

theorem six_checked : ∀ (x a b c d e : Bool), sixOK x a b c d e = true := by
  decide +kernel

theorem add_checked : ∀ (a b c d e f g : Bool), addOK a b c d e f g = true := by
  decide +kernel

theorem finish_checked : ∀ (a b c d e : Bool), finishOK a b c d e = true := by
  decide +kernel

#print axioms five_checked
#print axioms six_checked
#print axioms add_checked
#print axioms finish_checked

end TopFour
