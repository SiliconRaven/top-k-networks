import TopK

/-! A direct statement of the result, with selection, gate orientation and
    the output positions spelled out. No input distribution is assumed. -/
namespace Review
open TopK

theorem fourLargest (n : ℕ) (hn : 6 ≤ n) :
    (∃ gs : List (Gate (Fin n)), gs.length = 3*n-10 ∧
      (∀ g ∈ gs, g.lo < g.hi) ∧
      (∀ (v : Fin n → ℕ) (i j : Fin n),
        i.val+4 < n → n ≤ j.val+4 → runVal gs v i ≤ runVal gs v j)) ∧
    (∀ (gs : List (Gate (Fin n))) (out : Finset (Fin n)), out.card = 4 →
      (∀ (v : Fin n → ℕ), Function.Injective v →
        ∀ i j, i ∉ out → j ∈ out → runVal gs v i ≤ runVal gs v j) →
      3*n-10 ≤ gs.length) := by
  obtain ⟨⟨gs,asc,ok,sz⟩,lb⟩ := optimal n hn
  constructor
  · refine ⟨gs,sz,asc,?_⟩
    intro v i j hi hj
    apply (ok.values (β := ℕ)).2 v i j
    · simp [lastFour, Nat.not_le.mpr hi]
    · simp [lastFour, hj]
  · intro net out count works
    exact lb net out ((selects_iff_distinct n net out).mpr ⟨count,works⟩)

end Review

#print axioms Review.fourLargest
#print axioms TopK.optimalValues
#print axioms TopK.runVal_perm
#print axioms TopK.upper_standard
#print axioms TopK.lower
#print axioms TopK.impossible3
#print axioms TopK.impossible4
#print axioms TopK.Finite.blocked0
#print axioms TopK.Finite.blocked1
#print axioms TopK.Finite.blocked2
#print axioms TopK.Finite.blocked3
#print axioms TopK.Finite.blocked4
#print axioms TopK.Finite.blocked5
#print axioms TopK.Finite.blocked6
#print axioms TopK.Finite.blocked7
#print axioms TopK.Finite.blocked8
#print axioms TopK.Finite.blocked9
#print axioms TopK.Finite.blocked10
#print axioms TopK.Finite.blocked11
#print axioms TopK.Finite.blocked12
#print axioms TopK.Finite.blocked13
#print axioms TopK.Finite.blocked14
