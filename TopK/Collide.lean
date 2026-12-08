import TopK.Witness

namespace TopK
variable {α : Type} [DecidableEq α] [Fintype α]
variable {p q : State α} {g : Gate α} {a b d : α}

/-- Coactivation of the designated root with the newly created weight-four wire. -/
theorem collide3 (tr : Turn p g q) (lo : p.w g.lo = 2) (hi : p.w g.hi = 2)
    (four : q.w g.lo = 4) (rt : q.w a = 1) (hr : p.w b = 1)
    (mode : Tag p d a ∨ Wide p d b ∧
      (∀ i x, (i = g.lo ∨ i = g.hi) → Tag p i x → x = a ∨ x = b))
    (touch : d = g.lo ∨ d = g.hi) : Together q {g.lo,a} := by
  have na : a ≠ g.lo := by intro h; subst a; omega
  have root : p.w a = 1 := (tr.other na).symm.trans rt
  have aux (i : α) (port : i = g.lo ∨ i = g.hi) (wt : p.w i = 2) :
      Together p {a,d,i} := by
    obtain ⟨x,tx⟩ := tag_exists p wt
    rcases mode with ta | ⟨wb,rule⟩
    · exact (ta.both tx).sub (by simp [Finset.insert_subset_iff])
    rcases rule i x port tx with ha | hb
    · subst x
      exact ((wb.tag hr).both tx).sub (by simp)
    · subst x
      exact (wb.overlap tx root).sub (by simp)
  have ht : Together p {a,g.lo,g.hi} := by
    rcases touch with e | e
    · subst d
      exact aux g.hi (.inr rfl) hi
    · subst d
      exact (aux g.lo (.inl rfl) lo).sub (by simp [Finset.insert_subset_iff])
  obtain ⟨s,sz,hs⟩ := ht
  have low : g.lo ∈ q.val s := by
    rw [tr.val, mem_step_lo]
    exact ⟨hs (by simp), hs (by simp)⟩
  exact ⟨s,sz,Finset.insert_subset low (Finset.singleton_subset_iff.mpr (tr.lit rt (hs (by simp))))⟩

#print axioms collide3
end TopK
