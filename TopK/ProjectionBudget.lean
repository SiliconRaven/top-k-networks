import TopK.Project
import TopK.Cut

namespace TopK
variable {α : Type} [DecidableEq α] [Fintype α]
variable {gs : List (Gate α)} {p t : State α}

/-- Translate projection savings into the exact six- and seven-wire budgets. -/
theorem getCut (path : Path false p gs t) (endState : EndState t)
    (six : p.lights.card = 6)
    (len : gs.length ≤ p.roots.card + 1 + (p.live.card - 6)) : Cut p := by
  have live : p.lights ⊆ p.live := by
    intro i m
    simp only [State.lights, State.live, Finset.mem_filter, Finset.mem_univ, true_and] at *
    omega
  have card : (p.live \ p.lights).card = p.live.card - 6 := by
    rw [Finset.card_sdiff_of_subset live, six]
  refine ⟨six, ?_, ?_, ?_⟩
  · obtain ⟨ls,out,bound,size,good⟩ := project path endState (Finset.Subset.refl p.lights)
    exact ⟨ls,out,by omega,size,fun s _ hs z => good s hs z⟩
  · intro i hi
    have sub : insert i p.lights ⊆ p.live := Finset.insert_subset (by simp [hi]) live
    have no : i ∉ p.lights := by simp [hi]
    have n : (p.live \ insert i p.lights).card = p.live.card - 7 := by
      rw [Finset.card_sdiff_of_subset sub, Finset.card_insert_of_notMem no, six]
    obtain ⟨ls,out,bound,size,good⟩ := project path endState (Finset.subset_insert i p.lights)
    exact ⟨ls,out,by omega,size,fun s _ hs z => good s hs z⟩
  · intro a ha r sz dark both
    obtain ⟨ls,out,bound,size,good⟩ := project_protected path endState
      (Finset.Subset.refl p.lights) ha sz dark (by
        intro i _ hi wi
        obtain ⟨u,hu,co⟩ := both i hi wi
        exact ⟨u,hu,co (by simp),co (by simp)⟩)
    exact ⟨ls,out,by omega,size,fun s req hs z => good s hs (req (by simp)) z⟩

end TopK
