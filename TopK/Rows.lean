import TopK.Cut
import TopK.Finite.BlockedCases

namespace TopK
open Finset
variable {α : Type} [DecidableEq α]

/-- Write the result using ordinary Finset literal notation so closed row
numbers reduce to expressions in the named wires. -/
private def asSet : List α → Finset α
  | [] => ∅
  | [x] => {x}
  | x :: y :: ys => insert x (asSet (y :: ys))

private theorem mem_asSet (x : α) (xs : List α) : x ∈ asSet xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [asSet]
  | cons a xs ih =>
    cases xs with
    | nil => simp [asSet]
    | cons b xs => simp only [asSet, mem_insert, List.mem_cons, ih]

private def indices (n v : Nat) := (List.finRange n).filter (fun i => v.testBit i.val)

private def readRow (xs : List α) (v : Nat) : Finset α :=
  asSet ((indices xs.length v).map xs.get)

private theorem row_eq (xs : List α) (v : Nat) :
    readRow xs v = (Finite.mask xs.length v).image xs.get := by
  ext x
  simp [readRow, indices, mem_asSet, Finite.mask]

variable [Fintype α]

private def tests (p : State α) (xs : List α) : List (List (Fin xs.length)) → Prop
  | [] => True
  | v :: vs => Together p (asSet (v.map xs.get)) ∧ tests p xs vs

private theorem test_mem {p : State α} {xs : List α} {vs : List Nat}
    (ht : tests p xs (vs.map (indices xs.length))) {v : Nat} (h : v ∈ vs) : Together p (readRow xs v) := by
  induction vs with
  | nil => simp at h
  | cons b vs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ht.1
    · exact ih ht.2 h

private theorem reject (p : State α) (xs : List α) {b : Nat} {rs : List Nat}
    {keep req : Finset α} (forbidden : Finite.Blocked xs.length b rs)
    (nd : xs.Nodup) (pack : CanPack p b keep req) (fits : asSet xs = keep)
    (guard : req = ∅ ∨ ∃ i : Fin xs.length, req = {xs.get i} ∧
      rs.all (fun v => v.testBit i.val) = true)
    (ht : tests p xs (rs.map (indices xs.length))) : False := by
  obtain ⟨gs, out, len, bound, ok⟩ := pack
  apply forbidden xs.get (List.nodup_iff_injective_get.mp nd) gs out len bound
  intro v hv
  apply ok
  · rcases guard with rfl | ⟨i, rfl, hall⟩
    · exact empty_subset _
    · apply singleton_subset_iff.mpr
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, List.all_eq_true.mp hall v hv⟩, rfl⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [← fits, mem_asSet]
    exact List.get_mem _ _
  · rw [← row_eq]
    exact test_mem ht hv

theorem rows0 (p : State α) (a b c u v w : α) (nd : [a,b,c,u,v,w].Nodup)
    (pack : CanPack p 3 {a,b,c,u,v,w} {a})
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h25 : Together p {a,u,v})
    (h41 : Together p {a,u,w}) (h49 : Together p {a,v,w}) : False := by
  apply reject p [a,b,c,u,v,w] Finite.blocked0 nd pack
    rfl (Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, by
      change [15,23,39,25,41,49].all (fun v => v.testBit 0) = true
      decide +kernel⟩)
  change tests p [a,b,c,u,v,w] ([15,23,39,25,41,49].map (indices 6))
  rw [show [15,23,39,25,41,49].map (indices 6) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,3,4],[0,3,5],[0,4,5]] by decide +kernel]
  exact ⟨h15,h23,h39,h25,h41,h49,True.intro⟩

theorem rows1 (p : State α) (a b c u v w : α) (nd : [a,b,c,u,v,w].Nodup)
    (pack : CanPack p 3 {a,b,c,u,v,w} {a})
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h25 : Together p {a,u,v})
    (h43 : Together p {a,b,u,w}) (h51 : Together p {a,b,v,w}) : False := by
  apply reject p [a,b,c,u,v,w] Finite.blocked1 nd pack
    rfl (Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, by
      change [15,23,39,25,43,51].all (fun v => v.testBit 0) = true
      decide +kernel⟩)
  change tests p [a,b,c,u,v,w] ([15,23,39,25,43,51].map (indices 6))
  rw [show [15,23,39,25,43,51].map (indices 6) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,3,4],[0,1,3,5],[0,1,4,5]] by decide +kernel]
  exact ⟨h15,h23,h39,h25,h43,h51,True.intro⟩

theorem rows2 (p : State α) (a b c u v w : α) (nd : [a,b,c,u,v,w].Nodup)
    (pack : CanPack p 4 {a,b,c,u,v,w} ∅)
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h27 : Together p {a,b,u,v})
    (h45 : Together p {a,c,u,w}) (h54 : Together p {b,c,v,w}) : False := by
  apply reject p [a,b,c,u,v,w] Finite.blocked2 nd pack
    rfl (Or.inl rfl)
  change tests p [a,b,c,u,v,w] ([15,23,39,27,45,54].map (indices 6))
  rw [show [15,23,39,27,45,54].map (indices 6) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,3,4],[0,2,3,5],[1,2,4,5]] by decide +kernel]
  exact ⟨h15,h23,h39,h27,h45,h54,True.intro⟩

theorem rows3 (p : State α) (a b c u v w : α) (nd : [a,b,c,u,v,w].Nodup)
    (pack : CanPack p 4 {a,b,c,u,v,w} ∅)
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h25 : Together p {a,u,v})
    (h41 : Together p {a,u,w}) (h49 : Together p {a,v,w})
    (h27 : Together p {a,b,u,v}) (h29 : Together p {a,c,u,v})
    (h43 : Together p {a,b,u,w}) (h45 : Together p {a,c,u,w}) : False := by
  apply reject p [a,b,c,u,v,w] Finite.blocked3 nd pack
    rfl (Or.inl rfl)
  change tests p [a,b,c,u,v,w] ([15,23,39,25,41,49,27,29,43,45].map (indices 6))
  rw [show [15,23,39,25,41,49,27,29,43,45].map (indices 6) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,3,4],[0,3,5],[0,4,5],
     [0,1,3,4],[0,2,3,4],[0,1,3,5],[0,2,3,5]] by decide +kernel]
  exact ⟨h15,h23,h39,h25,h41,h49,h27,h29,h43,h45,True.intro⟩

theorem rows4 (p : State α) (a b c u v w : α) (nd : [a,b,c,u,v,w].Nodup)
    (pack : CanPack p 4 {a,b,c,u,v,w} ∅)
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h25 : Together p {a,u,v})
    (h43 : Together p {a,b,u,w}) (h51 : Together p {a,b,v,w})
    (h27 : Together p {a,b,u,v}) (h29 : Together p {a,c,u,v}) : False := by
  apply reject p [a,b,c,u,v,w] Finite.blocked4 nd pack
    rfl (Or.inl rfl)
  change tests p [a,b,c,u,v,w] ([15,23,39,25,43,51,27,29].map (indices 6))
  rw [show [15,23,39,25,43,51,27,29].map (indices 6) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,3,4],[0,1,3,5],[0,1,4,5],
     [0,1,3,4],[0,2,3,4]] by decide +kernel]
  exact ⟨h15,h23,h39,h25,h43,h51,h27,h29,True.intro⟩

theorem rows5 (p : State α) (a b c u v w : α) (nd : [a,b,c,u,v,w].Nodup)
    (pack : CanPack p 4 {a,b,c,u,v,w} ∅)
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h25 : Together p {a,u,v})
    (h43 : Together p {a,b,u,w}) (h51 : Together p {a,b,v,w})
    (h45 : Together p {a,c,u,w}) (h53 : Together p {a,c,v,w}) : False := by
  apply reject p [a,b,c,u,v,w] Finite.blocked5 nd pack
    rfl (Or.inl rfl)
  change tests p [a,b,c,u,v,w] ([15,23,39,25,43,51,45,53].map (indices 6))
  rw [show [15,23,39,25,43,51,45,53].map (indices 6) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,3,4],[0,1,3,5],[0,1,4,5],
     [0,2,3,5],[0,2,4,5]] by decide +kernel]
  exact ⟨h15,h23,h39,h25,h43,h51,h45,h53,True.intro⟩

theorem rows6 (p : State α) (a b c u v w h : α) (nd : [a,b,c,u,v,w,h].Nodup)
    (pack : CanPack p 5 (insert h {a,b,c,u,v,w}) ∅)
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h25 : Together p {a,u,v})
    (h41 : Together p {a,u,w}) (h49 : Together p {a,v,w})
    (h71 : Together p {a,b,c,h}) (h75 : Together p {a,b,u,h})
    (h83 : Together p {a,b,v,h}) (h99 : Together p {a,b,w,h}) : False := by
  apply reject p [a,b,c,u,v,w,h] Finite.blocked6 nd pack
    (by ext; simp [asSet, or_left_comm, or_comm]) (Or.inl rfl)
  change tests p [a,b,c,u,v,w,h] ([15,23,39,25,41,49,71,75,83,99].map (indices 7))
  rw [show [15,23,39,25,41,49,71,75,83,99].map (indices 7) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,3,4],[0,3,5],[0,4,5],
     [0,1,2,6],[0,1,3,6],[0,1,4,6],[0,1,5,6]] by decide +kernel]
  exact ⟨h15,h23,h39,h25,h41,h49,h71,h75,h83,h99,True.intro⟩

theorem rows7 (p : State α) (a b c u v w h : α) (nd : [a,b,c,u,v,w,h].Nodup)
    (pack : CanPack p 5 (insert h {a,b,c,u,v,w}) ∅)
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h25 : Together p {a,u,v})
    (h43 : Together p {a,b,u,w}) (h51 : Together p {a,b,v,w})
    (h71 : Together p {a,b,c,h}) (h75 : Together p {a,b,u,h})
    (h83 : Together p {a,b,v,h}) (h99 : Together p {a,b,w,h}) : False := by
  apply reject p [a,b,c,u,v,w,h] Finite.blocked7 nd pack
    (by ext; simp [asSet, or_left_comm, or_comm]) (Or.inl rfl)
  change tests p [a,b,c,u,v,w,h] ([15,23,39,25,43,51,71,75,83,99].map (indices 7))
  rw [show [15,23,39,25,43,51,71,75,83,99].map (indices 7) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,3,4],[0,1,3,5],[0,1,4,5],
     [0,1,2,6],[0,1,3,6],[0,1,4,6],[0,1,5,6]] by decide +kernel]
  exact ⟨h15,h23,h39,h25,h43,h51,h71,h75,h83,h99,True.intro⟩

theorem rows8 (p : State α) (a b c u v w h : α) (nd : [a,b,c,u,v,w,h].Nodup)
    (pack : CanPack p 5 (insert h {a,b,c,u,v,w}) ∅)
    (h15 : Together p {a,b,c,u}) (h23 : Together p {a,b,c,v})
    (h39 : Together p {a,b,c,w}) (h25 : Together p {a,u,v})
    (h43 : Together p {a,b,u,w}) (h51 : Together p {a,b,v,w})
    (h71 : Together p {a,b,c,h}) (h77 : Together p {a,c,u,h})
    (h85 : Together p {a,c,v,h}) : False := by
  apply reject p [a,b,c,u,v,w,h] Finite.blocked8 nd pack
    (by ext; simp [asSet, or_left_comm, or_comm]) (Or.inl rfl)
  change tests p [a,b,c,u,v,w,h] ([15,23,39,25,43,51,71,77,85].map (indices 7))
  rw [show [15,23,39,25,43,51,71,77,85].map (indices 7) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,3,4],[0,1,3,5],[0,1,4,5],
     [0,1,2,6],[0,2,3,6],[0,2,4,6]] by decide +kernel]
  exact ⟨h15,h23,h39,h25,h43,h51,h71,h77,h85,True.intro⟩

theorem rows9 (p : State α) (a b c d u v : α) (nd : [a,b,c,d,u,v].Nodup)
    (pack : CanPack p 5 {a,b,c,d,u,v} ∅)
    (h15 : Together p {a,b,c,d}) (h51 : Together p {a,b,u,v})
    (h29 : Together p {a,c,d,u}) (h27 : Together p {a,b,d,u})
    (h23 : Together p {a,b,c,u}) (h46 : Together p {b,c,d,v})
    (h43 : Together p {a,b,d,v}) (h39 : Together p {a,b,c,v}) : False := by
  apply reject p [a,b,c,d,u,v] Finite.blocked9 nd pack
    rfl (Or.inl rfl)
  change tests p [a,b,c,d,u,v] ([15,51,29,27,23,46,43,39].map (indices 6))
  rw [show [15,51,29,27,23,46,43,39].map (indices 6) =
    [[0,1,2,3],[0,1,4,5],[0,2,3,4],[0,1,3,4],[0,1,2,4],[1,2,3,5],
     [0,1,3,5],[0,1,2,5]] by decide +kernel]
  exact ⟨h15,h51,h29,h27,h23,h46,h43,h39,True.intro⟩

theorem rows10 (p : State α) (a b c d u v : α) (nd : [a,b,c,d,u,v].Nodup)
    (pack : CanPack p 4 {a,b,c,d,u,v} {a})
    (h15 : Together p {a,b,c,d}) (h49 : Together p {a,u,v})
    (h29 : Together p {a,c,d,u}) (h27 : Together p {a,b,d,u})
    (h23 : Together p {a,b,c,u}) (h45 : Together p {a,c,d,v})
    (h43 : Together p {a,b,d,v}) (h39 : Together p {a,b,c,v}) : False := by
  apply reject p [a,b,c,d,u,v] Finite.blocked10 nd pack
    rfl (Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, by
      change [15,49,29,27,23,45,43,39].all (fun v => v.testBit 0) = true
      decide +kernel⟩)
  change tests p [a,b,c,d,u,v] ([15,49,29,27,23,45,43,39].map (indices 6))
  rw [show [15,49,29,27,23,45,43,39].map (indices 6) =
    [[0,1,2,3],[0,4,5],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,2,3,5],
     [0,1,3,5],[0,1,2,5]] by decide +kernel]
  exact ⟨h15,h49,h29,h27,h23,h45,h43,h39,True.intro⟩

theorem rows11 (p : State α) (a b c d u v : α) (nd : [a,b,c,d,u,v].Nodup)
    (pack : CanPack p 5 {a,b,c,d,u,v} ∅)
    (h15 : Together p {a,b,c,d}) (h49 : Together p {a,u,v})
    (h29 : Together p {a,c,d,u}) (h27 : Together p {a,b,d,u})
    (h23 : Together p {a,b,c,u}) (h45 : Together p {a,c,d,v})
    (h43 : Together p {a,b,d,v}) (h39 : Together p {a,b,c,v})
    (h51 : Together p {a,b,u,v}) (h53 : Together p {a,c,u,v})
    (h57 : Together p {a,d,u,v}) : False := by
  apply reject p [a,b,c,d,u,v] Finite.blocked11 nd pack
    rfl (Or.inl rfl)
  change tests p [a,b,c,d,u,v] ([15,49,29,27,23,45,43,39,51,53,57].map (indices 6))
  rw [show [15,49,29,27,23,45,43,39,51,53,57].map (indices 6) =
    [[0,1,2,3],[0,4,5],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,2,3,5],
     [0,1,3,5],[0,1,2,5],[0,1,4,5],[0,2,4,5],[0,3,4,5]] by decide +kernel]
  exact ⟨h15,h49,h29,h27,h23,h45,h43,h39,h51,h53,h57,True.intro⟩

theorem rows12 (p : State α) (a b c d u v h : α) (nd : [a,b,c,d,u,v,h].Nodup)
    (pack : CanPack p 6 (insert h {a,b,c,d,u,v}) ∅)
    (h15 : Together p {a,b,c,d}) (h49 : Together p {a,u,v})
    (h29 : Together p {a,c,d,u}) (h27 : Together p {a,b,d,u})
    (h23 : Together p {a,b,c,u}) (h45 : Together p {a,c,d,v})
    (h43 : Together p {a,b,d,v}) (h39 : Together p {a,b,c,v})
    (h71 : Together p {a,b,c,h}) (h75 : Together p {a,b,d,h})
    (h83 : Together p {a,b,u,h}) (h99 : Together p {a,b,v,h}) : False := by
  apply reject p [a,b,c,d,u,v,h] Finite.blocked12 nd pack
    (by ext; simp [asSet, or_left_comm, or_comm]) (Or.inl rfl)
  change tests p [a,b,c,d,u,v,h] ([15,49,29,27,23,45,43,39,71,75,83,99].map (indices 7))
  rw [show [15,49,29,27,23,45,43,39,71,75,83,99].map (indices 7) =
    [[0,1,2,3],[0,4,5],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,2,3,5],
     [0,1,3,5],[0,1,2,5],[0,1,2,6],[0,1,3,6],[0,1,4,6],[0,1,5,6]] by decide +kernel]
  exact ⟨h15,h49,h29,h27,h23,h45,h43,h39,h71,h75,h83,h99,True.intro⟩

theorem rows13 (p : State α) (a b c d u v : α) (nd : [a,b,c,d,u,v].Nodup)
    (pack : CanPack p 7 {a,b,c,d,u,v} ∅)
    (h15 : Together p {a,b,c,d}) (h23 : Together p {a,b,c,u})
    (h39 : Together p {a,b,c,v}) (h27 : Together p {a,b,d,u})
    (h43 : Together p {a,b,d,v}) (h51 : Together p {a,b,u,v})
    (h29 : Together p {a,c,d,u}) (h45 : Together p {a,c,d,v})
    (h53 : Together p {a,c,u,v}) (h57 : Together p {a,d,u,v})
    (h30 : Together p {b,c,d,u}) (h46 : Together p {b,c,d,v})
    (h54 : Together p {b,c,u,v}) (h58 : Together p {b,d,u,v})
    (h60 : Together p {c,d,u,v}) : False := by
  apply reject p [a,b,c,d,u,v] Finite.blocked13 nd pack
    rfl (Or.inl rfl)
  change tests p [a,b,c,d,u,v] ([15,23,39,27,43,51,29,45,53,57,30,46,54,58,60].map (indices 6))
  rw [show [15,23,39,27,43,51,29,45,53,57,30,46,54,58,60].map (indices 6) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,3,4],[0,1,3,5],[0,1,4,5],
     [0,2,3,4],[0,2,3,5],[0,2,4,5],[0,3,4,5],[1,2,3,4],[1,2,3,5],
     [1,2,4,5],[1,3,4,5],[2,3,4,5]] by decide +kernel]
  exact ⟨h15,h23,h39,h27,h43,h51,h29,h45,h53,h57,h30,h46,h54,h58,h60,True.intro⟩

theorem rows14 (p : State α) (a b c d u v : α) (nd : [a,b,c,d,u,v].Nodup)
    (pack : CanPack p 6 {a,b,c,d,u,v} ∅)
    (h15 : Together p {a,b,c,d}) (h23 : Together p {a,b,c,u})
    (h39 : Together p {a,b,c,v}) (h27 : Together p {a,b,d,u})
    (h43 : Together p {a,b,d,v}) (h51 : Together p {a,b,u,v})
    (h29 : Together p {a,c,d,u}) (h45 : Together p {a,c,d,v})
    (h53 : Together p {a,c,u,v}) (h57 : Together p {a,d,u,v})
    (h30 : Together p {b,c,d,u}) : False := by
  apply reject p [a,b,c,d,u,v] Finite.blocked14 nd pack
    rfl (Or.inl rfl)
  change tests p [a,b,c,d,u,v] ([15,23,39,27,43,51,29,45,53,57,30].map (indices 6))
  rw [show [15,23,39,27,43,51,29,45,53,57,30].map (indices 6) =
    [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,3,4],[0,1,3,5],[0,1,4,5],
     [0,2,3,4],[0,2,3,5],[0,2,4,5],[0,3,4,5],[1,2,3,4]] by decide +kernel]
  exact ⟨h15,h23,h39,h27,h43,h51,h29,h45,h53,h57,h30,True.intro⟩

#print axioms rows0
#print axioms rows12
#print axioms rows13
end TopK
