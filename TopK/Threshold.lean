import TopK.Basic

/-! The zero-one principle for unordered four-selection, including ties. -/

namespace TopK

variable {α : Type} [DecidableEq α] {β : Type*} [LinearOrder β]

/-- A gate keeps the smaller value on its designated low wire. -/
def stepVal (g : Gate α) (v : α → β) (i : α) : β :=
  if i = g.lo then min (v g.lo) (v g.hi)
  else if i = g.hi then max (v g.lo) (v g.hi)
  else v i

def runVal (gs : List (Gate α)) (v : α → β) : α → β :=
  gs.foldl (fun z g => stepVal g z) v

theorem runVal_perm (gs : List (Gate α)) (v : α → β) :
    ∃ σ : Equiv.Perm α, ∀ i, runVal gs v i = v (σ i) := by
  induction gs generalizing v with
  | nil => exact ⟨Equiv.refl α, fun _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨σ,hs⟩ := ih (stepVal g v)
    rcases le_total (v g.lo) (v g.hi) with ok | flip
    · refine ⟨σ, fun i => (hs i).trans ?_⟩
      simp only [stepVal, min_eq_left ok, max_eq_right ok]
      split <;> simp_all
    · refine ⟨σ.trans (Equiv.swap g.lo g.hi), fun i => (hs i).trans ?_⟩
      simp only [stepVal, min_eq_right flip, max_eq_left flip,
        Equiv.trans_apply, Equiv.swap_apply_def]
      split_ifs <;> rfl

/-- The selected wires hold values at least as large as every other output. -/
def SelectsValues (gs : List (Gate α)) (out : Finset α) (β : Type*) [LinearOrder β] : Prop :=
  out.card = 4 ∧ ∀ (v : α → β) i j, i ∉ out → j ∈ out → runVal gs v i ≤ runVal gs v j

variable {gs : List (Gate α)} {out : Finset α}

theorem Selects.fills (h : Selects gs out) (s : Finset α) (hs : 4 ≤ s.card) :
    out ⊆ run gs s := by
  obtain ⟨t,ht,sz⟩ := Finset.exists_subset_card_eq hs
  have e : run gs t = out := Finset.eq_of_subset_of_card_le (h.2 t sz.le)
    (by simp [h.1, sz])
  rw [← e]
  exact run_mono gs ht

theorem Selects.count (h : Selects gs out) (s : Finset α) :
    (out ∩ run gs s).card = min 4 s.card := by
  rcases le_total s.card 4 with a | b
  · rw [Finset.inter_eq_right.mpr (h.2 s a), run_card, min_eq_right a]
  · rw [Finset.inter_eq_left.mpr (h.fills s b), h.1, min_eq_left b]

variable [Fintype α]

/-- Inputs equal to the threshold count as high. -/
def threshold (v : α → β) (t : β) : Finset α :=
  Finset.univ.filter fun i => t ≤ v i

omit [DecidableEq α] in
@[simp] theorem mem_threshold (v : α → β) (t : β) (i : α) :
    i ∈ threshold v t ↔ t ≤ v i := by simp [threshold]

theorem threshold_step (g : Gate α) (v : α → β) (t : β) :
    threshold (stepVal g v) t = step g (threshold v t) := by
  ext i
  by_cases a : i = g.lo
  · subst i
    simp [stepVal]
  by_cases b : i = g.hi
  · subst i
    simp [stepVal, a]
  simp [stepVal, a, b, mem_step_other _ _ a b]

theorem threshold_run (gs : List (Gate α)) (v : α → β) (t : β) :
    threshold (runVal gs v) t = run gs (threshold v t) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change threshold (runVal gs (stepVal g v)) t = _
    rw [ih, threshold_step, run_cons]

theorem Selects.count_threshold (h : Selects gs out) (v : α → β) (t : β) :
    (out ∩ threshold (runVal gs v) t).card = min 4 (threshold v t).card := by
  rw [threshold_run, h.count]

theorem Selects.values (h : Selects gs out) : SelectsValues gs out β := by
  refine ⟨h.1, ?_⟩
  intro v i j ni hj
  let t := runVal gs v i
  have hi : i ∈ run gs (threshold v t) := by rw [← threshold_run, mem_threshold]
  have large : 4 ≤ (threshold v t).card := by
    by_contra ht
    exact ni (h.2 _ (by omega) hi)
  have kj := h.fills _ large hj
  rwa [← threshold_run, mem_threshold] at kj

private theorem small_threshold (s : Finset α) (v : α → β) (t : β)
    (sz : out.card = 4) (hs : s.card ≤ 4) (hv : threshold v t = s)
    (ordered : ∀ i j, i ∉ out → j ∈ out → runVal gs v i ≤ runVal gs v j) :
    run gs s ⊆ out := by
  have id : threshold (runVal gs v) t = run gs s := by rw [threshold_run, hv]
  intro i hi
  by_contra no
  have all : out ⊆ run gs s := by
    intro j hj
    rw [← id, mem_threshold] at hi ⊢
    exact hi.trans (ordered i j no hj)
  exact no ((Finset.eq_of_subset_of_card_le all (by simpa [sz] using hs)).symm ▸ hi)

theorem selects_iff_values [Nontrivial β] : Selects gs out ↔ SelectsValues gs out β := by
  refine ⟨Selects.values, fun h => ⟨h.1, ?_⟩⟩
  obtain ⟨lo,hi,lt⟩ := exists_pair_lt β
  intro s hs
  let v := fun i => if i ∈ s then hi else lo
  have hv : threshold v hi = s := by
    ext i
    by_cases hm : i ∈ s <;> simp [v, hm, lt.not_ge]
  exact small_threshold s v hi h.1 hs hv (h.2 v)

/-- Testing all-distinct natural-number inputs also suffices. -/
theorem selects_iff_distinct (n : ℕ) (gs : List (Gate (Fin n))) (out : Finset (Fin n)) :
    Selects gs out ↔ out.card = 4 ∧ ∀ (v : Fin n → ℕ), Function.Injective v →
      ∀ i j, i ∉ out → j ∈ out → runVal gs v i ≤ runVal gs v j := by
  refine ⟨fun h => ⟨h.1, fun v _ => h.values.2 v⟩, fun h => ⟨h.1, ?_⟩⟩
  intro s hs
  let v := fun i : Fin n => if i ∈ s then n + i.val else i.val
  have hv : threshold v n = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [v, hi, i.isLt.not_ge]
  have inj : Function.Injective v := by
    intro i j h
    apply Fin.ext
    simp only [v] at h
    split at h <;> split at h <;> omega
  exact small_threshold s v n h.1 hs hv (h.2 v inj)

#print axioms runVal_perm
#print axioms Selects.count_threshold
#print axioms selects_iff_values
#print axioms selects_iff_distinct

end TopK
