import TopK.Budget
import TopK.Colors
import TopK.Constraints
import TopK.Four
import TopK.Normal
import TopK.Prefixes
import TopK.ProjectionBudget
import TopK.Standard
import TopK.Threshold

/-! Exact size of an unordered four-selector. -/
namespace TopK

/-- Every valid network, with either orientation of each gate and any
four designated output wires, meets the lower bound. -/
theorem lower {α : Type} [Fintype α] [DecidableEq α]
    (hn : 6 ≤ Fintype.card α) (gs : List (Gate α)) (out : Finset α)
    (ok : Selects gs out) : 3 * Fintype.card α - 10 ≤ gs.length := by
  by_contra! short
  obtain ⟨ls,t,path,len,live⟩ := normalize gs out ok
  have init : ∀ i, (initial α).w i = 1 := fun _ => rfl
  obtain ⟨p,pre,post,front,back,ed,six,many,budget⟩ :=
    cutBudget init hn path live (len.trans_lt short)
  have cut := getCut back ed six budget
  by_cases three : p.roots.card = 3
  · obtain ⟨a,rules⟩ := Colors.rules3 cut three (constraints cut three)
    exact impossible3 front init hn three rules
  · obtain ⟨four,a,rules⟩ := cutFour cut (by omega)
    exact impossible4 front init hn four rules

/-- A standard network attains the bound. Even arbitrary directed gates
and a freely chosen fixed set of four outputs cannot improve it. -/
theorem optimal (n : ℕ) (hn : 6 ≤ n) :
    (∃ gs : List (Gate (Fin n)), Standard gs ∧
      Selects gs (lastFour n) ∧ gs.length = 3*n-10) ∧
    (∀ (gs : List (Gate (Fin n))) (out : Finset (Fin n)),
      Selects gs out → 3*n-10 ≤ gs.length) := by
  refine ⟨upper_standard n hn, ?_⟩
  intro gs out ok
  simpa using lower (α := Fin n) (by simpa using hn) gs out ok

/-- The same optimality statement in the min/max model. The lower bound
needs at least two possible input values. Repeated input values are allowed. -/
theorem optimalValues (n : ℕ) (hn : 6 ≤ n) (β : Type*) [LinearOrder β] [Nontrivial β] :
    (∃ gs : List (Gate (Fin n)), Standard gs ∧
      SelectsValues gs (lastFour n) β ∧ gs.length = 3*n-10) ∧
    (∀ (gs : List (Gate (Fin n))) (out : Finset (Fin n)),
      SelectsValues gs out β → 3*n-10 ≤ gs.length) := by
  obtain ⟨⟨gs,s,ok,len⟩,lb⟩ := optimal n hn
  exact ⟨⟨gs,s,ok.values,len⟩,fun net out good => lb net out (selects_iff_values.mpr good)⟩

end TopK
