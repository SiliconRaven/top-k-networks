import TopK.State

namespace TopK
variable {α : Type} [DecidableEq α]

theorem pick3 {s : Finset α} (h : s.card = 3) :
    ∃ a b c, s = {a,b,c} ∧ [a,b,c].Nodup := by
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := Finset.card_eq_three.mp h
  exact ⟨a,b,c,e,by simp [ab,ac,bc]⟩

variable [Fintype α]

abbrev State.doubles (p : State α) := Finset.univ.filter (fun i => p.w i = 2)

theorem doubleCount (p : State α) : p.roots.card + p.doubles.card = p.lights.card := by
  have e : p.roots ∪ p.doubles = p.lights := by
    ext i
    simp only [State.roots, State.doubles, State.lights, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have := p.pos i
    omega
  have d : Disjoint p.roots p.doubles := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    omega
  rw [← e, Finset.card_union_of_disjoint d]

theorem rootNext (p : State α) (xs : List α) (lt : xs.length < p.roots.card) :
    ∃ i, p.w i = 1 ∧ i ∉ xs := by
  obtain ⟨i,hi,ho⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (List.toFinset_card_le xs) lt)
  exact ⟨i,(Finset.mem_filter.mp hi).2,by simpa using ho⟩

theorem labelSix (p : State α) (hs : p.lights.card = 6) {a b c d u v : α}
    (nd : [a,b,c,d,u,v].Nodup) (ha : p.w a ≤ 2) (hb : p.w b ≤ 2)
    (hc : p.w c ≤ 2) (hd : p.w d ≤ 2) (hu : p.w u ≤ 2) (hv : p.w v ≤ 2) :
    p.lights = {a,b,c,d,u,v} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, ha,hb,hc,hd,hu,hv]
  · have h := List.toFinset_card_of_nodup nd
    simpa [hs] using h.ge

end TopK
