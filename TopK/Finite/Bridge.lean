import TopK.Basic
import TopK.Finite.Model
import Mathlib.Data.List.FinRange

namespace TopK.Finite

variable {α : Type}

/-- The list of named columns never has to include all ambient wires. -/
private def bit (xs : List (α × Nat)) (x : α) (i : Nat) : Prop :=
  ∃ n, (x,n) ∈ xs ∧ n.testBit i = true

private theorem bit_cons (a : α) (n : Nat) (xs : List (α × Nat)) (x : α) (i : Nat) :
    bit ((a,n)::xs) x i ↔ (x = a ∧ n.testBit i = true) ∨ bit xs x i := by
  simp only [bit, List.mem_cons, Prod.mk.injEq]
  aesop

private theorem bit_out {xs : List (α × Nat)} {x : α} (h : x ∉ xs.map Prod.fst)
    (i : Nat) : ¬bit xs x i := by
  rintro ⟨n, hn, _⟩
  exact h (List.mem_map.mpr ⟨(x,n), hn, rfl⟩)

private def Represents (xs : List (α × Nat)) (r : Nat → Finset α) : Prop :=
  ∀ i x, x ∈ r i ↔ bit xs x i

private theorem Represents.perm {xs ys : List (α × Nat)} {r : Nat → Finset α}
    (h : Represents xs r) (p : xs.Perm ys) : Represents ys r := by
  intro i x
  simp only [h i x, bit, p.mem_iff]

variable [DecidableEq α]

private theorem pick {xs : List (α × Nat)} {a : α} (ha : a ∈ xs.map Prod.fst) :
    ∃ b ys, xs.Perm ((a,b)::ys) := by
  obtain ⟨⟨x,b⟩, hx, rfl⟩ := List.mem_map.mp ha
  exact ⟨b, _, List.perm_cons_erase hx⟩

private theorem terminal_count {xs : List (α × Nat)} {r : Nat → Finset α} {out : Finset α}
    (nd : (xs.map Prod.fst).Nodup) (h : Represents xs r) (fits : ∀ i, r i ⊆ out) :
    ((xs.map Prod.snd).filter (fun x => x != 0)).length ≤ out.card := by
  let nz := xs.filter (fun p => p.2 != 0)
  have nd' : (nz.map Prod.fst).Nodup := (List.filter_sublist.map Prod.fst).nodup nd
  have sub : (nz.map Prod.fst).toFinset ⊆ out := by
    intro x hx
    obtain ⟨⟨x,n⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨mem, nonzero⟩ := List.mem_filter.mp hm
    have existsBit : ∃ i, n.testBit i = true := by
      by_contra no
      have z : n = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp [show n.testBit i = false from Bool.eq_false_iff.mpr (fun e => no ⟨i,e⟩)]
      simp [z] at nonzero
    obtain ⟨i, hi⟩ := existsBit
    exact fits i ((h i x).mpr ⟨n, mem, hi⟩)
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd', List.length_map] at count
  simpa only [List.filter_map, List.length_map, Function.comp_def] using count

/-- Comparison of two named wires is an AND/OR update. If the upper wire
is unnamed the update just relocates the lower column. -/
private theorem sound (gs : List (Gate α)) (out : Finset α) (small : out.card ≤ 4)
    (xs : List (α × Nat)) (r : Nat → Finset α) (nd : (xs.map Prod.fst).Nodup)
    (enc : Represents xs r) (hits : ∀ i, run gs (r i) ⊆ out) :
    Solvable gs.length (xs.map Prod.snd) := by
  induction gs generalizing xs r with
  | nil => exact .done ((terminal_count nd enc hits).trans small)
  | cons g gs ih =>
    let s := fun i => step g (r i)
    have ok : ∀ i, run gs (s i) ⊆ out := hits
    by_cases hl : g.lo ∈ xs.map Prod.fst
    · obtain ⟨a,ys,p⟩ := pick hl
      have e := enc.perm p
      have d := (p.map Prod.fst).nodup_iff.mp nd
      obtain ⟨lo, dy⟩ := List.nodup_cons.mp d
      by_cases hh : g.hi ∈ ys.map Prod.fst
      · obtain ⟨b,zs,p'⟩ := pick hh
        have perm := p.trans (p'.cons (g.lo,a))
        have en := enc.perm perm
        have dn := (perm.map Prod.fst).nodup_iff.mp nd
        have zl : g.lo ∉ zs.map Prod.fst := by
          intro hc
          exact lo ((p'.map Prod.fst).mem_iff.mpr (by simp [hc]))
        have zh : g.hi ∉ zs.map Prod.fst :=
          (List.nodup_cons.mp ((p'.map Prod.fst).nodup_iff.mp dy)).1
        let next := (g.lo, a &&& b)::(g.hi, a ||| b)::zs
        have eo : Represents next s := by
          intro i x
          by_cases xl : x = g.lo
          · subst x
            simp [s, next, en i, bit_cons, bit_out zl i, bit_out zh i, g.ne, g.ne.symm]
          by_cases xh : x = g.hi
          · subst x
            simp [s, next, en i, bit_cons, bit_out zl i, bit_out zh i, g.ne, g.ne.symm]
          · simp [s, mem_step_other g _ xl xh, next, en i, bit_cons, xl, xh]
        exact Solvable.step (perm.map Prod.snd) (ih next s dn eo ok)
      · let next := (g.hi,a)::ys
        have eo : Represents next s := by
          intro i x
          by_cases xl : x = g.lo
          · subst x
            simp [s, next, e i, bit_cons, bit_out lo i, bit_out hh i, g.ne, g.ne.symm]
          by_cases xh : x = g.hi
          · subst x
            simp [s, next, e i, bit_cons, bit_out lo i, bit_out hh i, g.ne.symm]
          · simp [s, mem_step_other g _ xl xh, next, e i, bit_cons, xl, xh]
        have res := ih next s (List.nodup_cons.mpr ⟨hh,dy⟩) eo ok
        exact (res.perm (p.map Prod.snd).symm).mono (by simp)
    · have unchanged (i) : s i = r i := by
        have empty : g.lo ∉ r i := fun m => bit_out hl i ((enc i g.lo).mp m)
        simp [s, step, empty]
      have eo : Represents xs s := by
        intro i x
        rw [unchanged]
        exact enc i x
      exact (ih xs s nd eo ok).mono (by simp)

/-- Wire 0 is the least significant bit of a row. -/
def mask (w v : Nat) : Finset (Fin w) :=
  Finset.univ.filter (fun i => v.testBit i.val = true)

/-- Ambient wires outside the embedding may participate freely. -/
def Blocked (w b : Nat) (rows : List Nat) : Prop :=
  ∀ {β : Type} [DecidableEq β] (emb : Fin w → β), Function.Injective emb →
  ∀ (gs : List (Gate β)) (out : Finset β), gs.length ≤ b → out.card ≤ 4 →
    (∀ v ∈ rows, run gs ((mask w v).image emb) ⊆ out) → False

/-- A small kernel computation checks the transpose and its dimensions. -/
def Matches (w : Nat) (rows cols : List Nat) : Bool :=
  ((List.finRange w).map (fun j => cols.getD j.val 0) == cols) &&
  (List.finRange w).all (fun j => decide (cols.getD j.val 0 < 2^rows.length) &&
    (List.range rows.length).all (fun i =>
      (cols.getD j.val 0).testBit i == (rows.getD i 0).testBit j.val))

theorem blocked {w b : Nat} {rows cols : List Nat} (h : Matches w rows cols = true)
    (forb : ¬ Solvable b cols) : Blocked w b rows := by
  intro β _ emb inj gs out budget small ok
  let col (j : Fin w) := cols.getD j.val 0
  let xs := (List.finRange w).map (fun j => (emb j, col j))
  let r (i : Nat) := (mask w (rows.getD i 0)).image emb
  simp only [Matches, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  have eq : xs.map Prod.snd = cols := by
    simpa only [xs, List.map_map, Function.comp_def, col] using h.1
  have nd : (xs.map Prod.fst).Nodup := by
    simp only [xs, List.map_map, Function.comp_def]
    exact (List.nodup_finRange w).map inj
  have test (j : Fin w) (i : Nat) :
      (col j).testBit i = (rows.getD i 0).testBit j.val := by
    have js := h.2 j (List.mem_finRange j)
    by_cases t : i < rows.length
    · exact js.2 i t
    · have pow : 2^rows.length ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have lt : col j < 2^i := lt_of_lt_of_le js.1 pow
      simp [Nat.testBit_lt_two_pow lt, List.getD_eq_getElem?_getD, t]
  have enc : Represents xs r := by
    intro i x
    change x ∈ (mask w (rows.getD i 0)).image emb ↔ bit xs x i
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨col j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      rw [test]
      exact (Finset.mem_filter.mp hj).2
    · rintro ⟨k, hk, hi⟩
      obtain ⟨j, _, je⟩ := List.mem_map.mp hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj je
      rw [test] at hi
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  have hit (i : Nat) : run gs (r i) ⊆ out := by
    by_cases t : i < rows.length
    · apply ok
      simp [List.getD_eq_getElem?_getD, t]
    · have empty : r i = ∅ := by
        simp [r, mask, List.getD_eq_getElem?_getD, t]
      have z := run_card gs (r i)
      rw [empty, Finset.card_empty] at z
      rw [empty, Finset.card_eq_zero.mp z]
      exact Finset.empty_subset _
  rw [← eq] at forb
  exact forb ((sound gs out small xs r nd enc hit).mono budget)

end TopK.Finite
