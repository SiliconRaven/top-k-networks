import TopK.Stable3

namespace TopK

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Split at the final merger, then use the stable three-root and
    four-root contradictions on opposite sides of that gate. -/
theorem impossible3 {p q : State α} {gs : List (Gate α)} {a : α}
    (chain : Path true p gs q) (init : ∀ i, p.w i = 1) (many : 6 ≤ Fintype.card α)
    (count : q.roots.card = 3) (rules : Rules q a) : False := by
  have all : p.roots = Finset.univ := by ext i; simp [init]
  have ne : p.roots ≠ q.roots := by
    intro e
    rw [← e,all,Finset.card_univ] at count
    omega
  obtain ⟨u,v,pre,post,g,start,tr,ok,lo,rest,same⟩ := chain.lastMerge ne
  obtain ⟨hi,wt,_⟩ := tr.merge ok lo
  have num : v.roots.card = 3 := by rw [same,count]
  exact impossible3pre start init many tr ok lo
    (stable_three rest same num rules wt (tr.hi.trans hi) (tr.wide lo))

end TopK
