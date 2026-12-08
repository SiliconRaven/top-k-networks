import TopK.Upper
import Mathlib.Logic.Equiv.Basic

namespace TopK
open Finset
variable {n : ℕ}

def Standard (gs : List (Gate (Fin n))) : Prop := ∀ g ∈ gs, g.lo < g.hi

def lastFour (n : ℕ) : Finset (Fin n) := univ.filter (fun i => n ≤ i.val + 4)

/-- Choose ascending names for the two outputs, preserving all other names. -/
private theorem ascending (g : Gate (Fin n)) (σ : Equiv.Perm (Fin n)) :
    ∃ τ : Equiv.Perm (Fin n), τ g.lo < τ g.hi ∧
      ((τ g.lo = σ g.lo ∧ τ g.hi = σ g.hi) ∨ (τ g.lo = σ g.hi ∧ τ g.hi = σ g.lo)) ∧
      ∀ i, i ≠ g.lo → i ≠ g.hi → τ i = σ i := by
  have ne := σ.injective.ne g.ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨σ,lt,.inl ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
  · let τ := (Equiv.swap g.lo g.hi).trans σ
    have lo : τ g.lo = σ g.hi := by simp [τ]
    have hi : τ g.hi = σ g.lo := by simp [τ]
    refine ⟨τ, by rw [lo,hi]; exact gt, .inr ⟨lo,hi⟩, ?_⟩
    intro i il ih
    exact congrArg σ (Equiv.swap_apply_of_ne_of_ne il ih)

/-- Untangling preserves the input-output behavior up to one fixed permutation. -/
private theorem untangle (gs : List (Gate (Fin n))) (σ : Equiv.Perm (Fin n)) :
    ∃ (ls : List (Gate (Fin n))) (τ : Equiv.Perm (Fin n)), Standard ls ∧
      ls.length=gs.length ∧ ∀ s t, (∀ i, σ i ∈ t ↔ i ∈ s) →
      ∀ i, τ i ∈ run ls t ↔ i ∈ run gs s := by
  induction gs generalizing σ with
  | nil => exact ⟨[],σ,by simp [Standard],rfl,fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨ρ,ord,pair,other⟩ := ascending g σ
    let b : Gate (Fin n) := ⟨ρ g.lo, ρ g.hi, ne_of_lt ord⟩
    obtain ⟨ls,τ,std,len,h⟩ := ih ρ
    refine ⟨b::ls,τ,?_,by simp [len],?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ord
      · exact std c hc
    intro s t eq
    apply h (step g s) (step b t)
    intro i
    by_cases lo : i = g.lo
    · subst i
      change b.lo ∈ step b t ↔ _
      rw [mem_step_lo,mem_step_lo]
      change (ρ g.lo ∈ t ∧ ρ g.hi ∈ t) ↔ _
      rcases pair with ⟨l,u⟩ | ⟨l,u⟩
      · rw [l,u,eq,eq]
      · rw [l,u,eq,eq,and_comm]
    by_cases hi : i = g.hi
    · subst i
      change b.hi ∈ step b t ↔ _
      rw [mem_step_hi,mem_step_hi]
      change (ρ g.lo ∈ t ∨ ρ g.hi ∈ t) ↔ _
      rcases pair with ⟨l,u⟩ | ⟨l,u⟩
      · rw [l,u,eq,eq]
      · rw [l,u,eq,eq,or_comm]
    rw [mem_step_other b t (ρ.injective.ne lo) (ρ.injective.ne hi),
      mem_step_other g s lo hi, other i lo hi, eq]

theorem lastFour_card (hn : 4 ≤ n) : (lastFour n).card = 4 := by
  let f : Fin 4 → Fin n := fun i => ⟨n-4+i.val, by have := i.isLt; omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e : n-4+i.val = n-4+j.val := congrArg Fin.val eq
    apply Fin.ext
    omega
  have eq : lastFour n = univ.image f := by
    ext i
    simp only [lastFour,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hi
      have v := i.isLt
      let j : Fin 4 := ⟨i.val-(n-4),by omega⟩
      exact ⟨j,Fin.ext (by change n-4+(i.val-(n-4)) = i.val; omega)⟩
    · rintro ⟨j,rfl⟩
      change n ≤ (n-4+j.val)+4
      omega
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem Standard.fixed {gs : List (Gate (Fin n))} (h : Standard gs) :
    run gs (lastFour n) = lastFour n := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have ord : g.lo.val < g.hi.val := h g (by simp)
    have no : ¬(g.lo ∈ lastFour n ∧ g.hi ∉ lastFour n) := by
      simp only [lastFour,mem_filter,mem_univ,true_and]
      omega
    have gate : step g (lastFour n) = lastFour n := if_neg no
    rw [run_cons,gate]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem standardize {gs : List (Gate (Fin n))} {out : Finset (Fin n)}
    (h : Selects gs out) :
    ∃ ls, Standard ls ∧ Selects ls (lastFour n) ∧ ls.length=gs.length := by
  obtain ⟨ls,τ,std,len,behave⟩ := untangle gs (Equiv.refl _)
  have size : 4 ≤ n := by simpa [h.1] using card_le_univ out
  have cover (s : Finset (Fin n)) (hs : s.card ≤ 4) : run ls s ⊆ out.image τ := by
    intro x hx
    obtain ⟨i,rfl⟩ := τ.surjective x
    exact mem_image_of_mem τ (h.2 s hs ((behave s s (fun _ => Iff.rfl) i).mp hx))
  have sz := lastFour_card size
  have sub := cover (lastFour n) sz.le
  rw [std.fixed] at sub
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ τ.injective, h.1, sz])
  exact ⟨ls,std,⟨sz,fun s hs => eq.symm ▸ cover s hs⟩,len⟩

theorem upper_standard (n : ℕ) (hn : 6 ≤ n) :
    ∃ gs, Standard gs ∧ Selects gs (lastFour n) ∧ gs.length = 3*n-10 := by
  obtain ⟨gs,out,h,size⟩ := upper n hn
  obtain ⟨ls,std,ok,len⟩ := standardize h
  exact ⟨ls,std,ok,len.trans size⟩

#print axioms upper_standard
end TopK
