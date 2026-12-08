import TopK.History
import TopK.Rules

namespace TopK

variable {α : Type} [DecidableEq α] [Fintype α]
variable {p q : State α} {g : Gate α} {a d : α} {s : Finset α}

/-- The four-input witness misses one designated root and includes the tracked wire. -/
structure Alert3 (p : State α) (a d : α) (s : Finset α) : Prop where
  size : s.card = 4
  off : a ∉ p.val s
  on : p.roots.erase a ⊆ p.val s
  hit : d ∈ p.val s
  both : ∀ i ∈ p.val s, p.w i = 4 → Together p {i,a}

private theorem kept (tr : Turn p g q) {i : α} (h : i ≠ g.lo) (hi : i ∈ p.val s) :
    i ∈ q.val s := by
  rw [tr.val]
  by_cases e : i = g.hi
  · subst i
    exact (mem_step_hi _ _).mpr (.inr hi)
  · exact (mem_step_other _ _ h e).mpr hi

private theorem Alert3.notRaised (al : Alert3 p a d s) (tr : Turn p g q)
    (ok : Gain p g q) (nr : p.w g.lo ≠ 1) (ha : p.w a = 1)
    (ban : p.w g.lo = 2 → g.hi ≠ a) : a ∉ q.val s := by
  have na : a ≠ g.lo := by intro h; exact nr (h ▸ ha)
  rw [tr.val]
  by_cases he : g.hi = a
  · rw [← he, mem_step_hi, he]
    rintro (lo | on)
    · have pos := p.pos g.lo
      have size := p.below lo
      rw [al.size] at size
      have two : p.w g.lo ≠ 2 := fun h => ban h he
      have up := tr.sum
      rw [he, ha] at up
      have tall : p.w g.lo = 4 ∧ 5 ≤ q.w g.lo := by
        unfold Gain level at ok
        split_ifs at ok <;> omega
      obtain ⟨r,small,both⟩ := al.both _ lo tall.1
      have h : g.lo ∈ q.val r := by
        rw [tr.val, mem_step_lo, he]
        exact ⟨both (by simp), both (by simp)⟩
      have := q.below h
      omega
    · exact al.off on
  · rw [mem_step_other _ _ na (Ne.symm he)]
    exact al.off

/-- When both non-root ports are on, they and the two other roots exhaust the witness. -/
private theorem Alert3.ports (al : Alert3 p a d s) (ha : p.w a = 1)
    (num : p.roots.card = 3) (hd : p.w d ≠ 1)
    (lo : g.lo ∈ p.val s) (hi : g.hi ∈ p.val s)
    (nr : p.w g.lo ≠ 1) (nh : p.w g.hi ≠ 1) : d = g.lo ∨ d = g.hi := by
  let R := p.roots.erase a
  have rc : R.card = 2 := by
    have e := Finset.card_erase_add_one (show a ∈ p.roots by simp [ha])
    unfold R
    omega
  have hn : g.hi ∉ R := by simp [R, nh]
  have ln : g.lo ∉ insert g.hi R := by simp [R, nr, g.ne]
  have e : insert g.lo (insert g.hi R) = p.val s := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset lo (Finset.insert_subset hi al.on)
    · simp [p.card, al.size, rc, ln, hn]
  have h := al.hit
  rw [← e] at h
  simpa [R, hd] using h

theorem Alert3.step (al : Alert3 p a d s) (tr : Turn p g q) (ok : Gain p g q)
    (nr : p.w g.lo ≠ 1) (ha : p.w a = 1) (num : p.roots.card = 3)
    (ban : p.w g.lo = 2 → g.hi ≠ a) (small : p.w d = 2 ∨ p.w d = 3)
    (coll : p.w g.lo = 2 → p.w g.hi = 2 → (d = g.lo ∨ d = g.hi) →
      q.w g.lo = 4 → Together q {g.lo,a}) :
    Alert3 q a (if d = g.lo ∧ p.w g.hi ≠ 1 then g.hi else d) s := by
  have na : a ≠ g.lo := by intro h; exact nr (h ▸ ha)
  have off := al.notRaised tr ok nr ha ban
  refine ⟨al.size, off, ?_, ?_, ?_⟩
  · rw [← tr.sameRoots nr]
    intro i hi
    have ni : i ≠ g.lo := by
      intro e
      subst i
      simp [nr] at hi
    exact kept tr ni (al.on hi)
  · by_cases dl : d = g.lo
    · have hold : g.lo ∈ p.val s := dl ▸ al.hit
      have high : g.hi ∈ q.val s := by rw [tr.val, mem_step_hi]; exact .inl hold
      by_cases hh : p.w g.hi = 1
      · have hne : g.hi ≠ a := fun e => off (e ▸ high)
        simp [dl, hh, tr.val, hold, al.on (show g.hi ∈ p.roots.erase a by simp [hne, hh])]
      · simpa [dl, hh] using high
    · simpa [dl] using kept tr dl al.hit
  · intro i hi four
    by_cases il : i = g.lo
    · subst i
      rw [tr.val, mem_step_lo] at hi
      have lo : p.w g.lo = 2 := by
        unfold Gain level at ok
        split_ifs at ok <;> omega
      have up := tr.sum
      have order := tr.order
      have hh : p.w g.hi = 2 := by omega
      exact coll lo hh (al.ports ha num (by omega) hi.1 hi.2 nr (by omega)) four
    have oi : p.w i = 4 := (tr.other il).symm.trans four
    by_cases old : i ∈ p.val s
    · obtain ⟨r,sz,ht⟩ := al.both i old oi
      refine ⟨r,sz,?_⟩
      exact Finset.insert_subset (kept tr il (ht (by simp)))
        (Finset.singleton_subset_iff.mpr (kept tr na (ht (by simp))))
    · have ih : i = g.hi := by
        by_contra e
        rw [tr.val, mem_step_other _ _ il e] at hi
        exact old hi
      subst i
      rw [tr.val, mem_step_hi] at hi
      have hl := hi.resolve_right old
      have low := p.below hl
      rw [al.size] at low
      have order := tr.order
      obtain ⟨r,sz,ht⟩ := al.both g.lo hl (by omega)
      have new : g.hi ∈ q.val r := by rw [tr.val, mem_step_hi]; exact .inl (ht (by simp))
      exact ⟨r,sz,Finset.insert_subset new (Finset.singleton_subset_iff.mpr (kept tr na (ht (by simp))))⟩

#print axioms Alert3.step

end TopK
