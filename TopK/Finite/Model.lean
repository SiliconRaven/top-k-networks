namespace TopK.Finite

/-- One natural number per wire, whose bits encode all test rows. -/
inductive Solvable : Nat → List Nat → Prop
  | done {b xs} : (xs.filter (fun x => x != 0)).length ≤ 4 → Solvable b xs
  | step {b xs ys a c} : List.Perm xs (a :: c :: ys) →
      Solvable b ((a &&& c) :: (a ||| c) :: ys) → Solvable (b+1) xs

theorem Solvable.perm {b xs ys} (h : Solvable b xs) (p : xs.Perm ys) : Solvable b ys := by
  cases h with
  | done h => exact .done ((p.filter (fun x => x != 0)).length_eq ▸ h)
  | step q h => exact .step (p.symm.trans q) h

theorem Solvable.mono {a b xs} (h : Solvable a xs) (p : a ≤ b) : Solvable b xs := by
  induction h generalizing b with
  | done h => exact .done h
  | step q h ih =>
    cases b with
    | zero => omega
    | succ b => exact .step q (ih (by omega))

end TopK.Finite
