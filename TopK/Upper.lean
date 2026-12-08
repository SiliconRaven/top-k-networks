import TopK.Basic

/-!
A four-selector from five-wire intermediate networks. The two-input extension
uses Green's construction in Knuth, TAOCP vol. 3, exercise 5.3.4-20(b).
For input sizes at least ten we combine two states with a 14-gate merge.
The large-size split is balanced. This file proves gate count and selection.
-/

namespace TopK
namespace Upper

variable {α : Type} [DecidableEq α]

private def bit (s : Finset α) (x : α) := decide (x ∈ s)

private theorem bit_step (g : Gate α) (s : Finset α) (x : α) :
    bit (step g s) x =
      if x = g.lo then bit s g.lo && bit s g.hi
      else if x = g.hi then bit s g.lo || bit s g.hi
      else bit s x := by
  by_cases hl : x = g.lo
  · subst x
    simp [bit, mem_step_lo, Bool.decide_and]
  by_cases hh : x = g.hi
  · subst x
    simp [hl, bit, mem_step_hi, Bool.decide_or]
  simp [hl, hh, bit, mem_step_other _ _ hl hh]

/-- If the last pair is inverted, at least two of the first three bits are high. -/
private def valid (a b c d e : Bool) : Bool :=
  !d || e || (a && b) || (a && c) || (b && c)

private def weight (s : Finset α) (l : List α) :=
  (l.map (fun x => (bit s x).toNat)).sum

private theorem weight_le (s : Finset α) (l : List α) (h : l.Nodup) :
    weight s l ≤ s.card := by
  have hw : weight s l = (l.toFinset ∩ s).card := by
    induction l with
    | nil => simp [weight]
    | cons a l ih =>
      simp only [List.nodup_cons] at h
      specialize ih h.2
      by_cases ha : a ∈ s
      · simp [weight, bit, ha, Finset.insert_inter_of_mem, h.1] at ih ⊢
        omega
      · simpa [weight, bit, ha] using ih
  rw [hw]
  exact Finset.card_le_card Finset.inter_subset_right

private structure State (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

private def wires (F : State α) : List α := [F.a,F.b,F.c,F.d,F.e]

private def legal (F : State α) (s : Finset α) : Prop :=
  valid (bit s F.a) (bit s F.b) (bit s F.c) (bit s F.d) (bit s F.e) = true

/-- Untouched wires keep their values. Each source wire dropped from the
    new state carries zero. -/
private structure Transfer (src dst : List α) (s t : Finset α) : Prop where
  outside : ∀ i ∉ src, bit t i = bit s i
  dropped : ∀ i ∈ src, i ∉ dst → bit t i = false

private structure Built (src : List α) (F : State α) (gs : List (Gate α)) : Prop where
  sub : wires F ⊆ src
  nodup : (wires F).Nodup
  size : gs.length + 14 = 3 * src.length
  good : ∀ s : Finset α, s.card ≤ 4 →
    legal F (run gs s) ∧ Transfer src (wires F) s (run gs s)

private theorem unchanged (gs : List (Gate α)) (s : Finset α) (i : α)
    (h : ∀ g ∈ gs, i ≠ g.lo ∧ i ≠ g.hi) : bit (run gs s) i = bit s i := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    have h' := h g (by simp)
    rw [run_cons, ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk)), bit_step,
      if_neg h'.1, if_neg h'.2]

/- The bit lemmas check finite gadgets by kernel reduction. Each following
   lemma lifts the same gates to distinct wires in a possibly larger network. -/
private def cmp (a b : Bool) : Bool × Bool := (a && b, a || b)

private theorem fiveBits : ∀ (a b c d e : Bool),
    ([a,b,c,d,e].map Bool.toNat).sum ≤ 4 →
    let (d, e) := cmp d e
    valid a b c d e = true := by
  decide +kernel

private theorem five (a b c d e : α) (nd : [a,b,c,d,e].Nodup) :
    ∃ gs : List (Gate α), gs.length = 1 ∧
      ∀ s : Finset α, s.card ≤ 4 →
        legal ⟨a,b,c,d,e⟩ (run gs s) ∧ Transfer [a,b,c,d,e] [a,b,c,d,e] s (run gs s) := by
  have distinct := nd
  simp at distinct
  let gs : List (Gate α) := [⟨d, e, by grind⟩]
  refine ⟨gs, rfl, ?_⟩
  intro s hs
  have bound := (weight_le s _ nd).trans hs
  have aux := fiveBits (bit s a) (bit s b) (bit s c) (bit s d) (bit s e) bound
  have hh : legal ⟨a,b,c,d,e⟩ (run gs s) := by
    simpa [cmp, gs, legal, bit_step, distinct, Ne.symm] using aux
  refine ⟨hh, ?_⟩
  constructor
  · intro y hy
    apply unchanged
    simp [gs] at hy ⊢
    grind
  · intro y hy ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ho
    grind

private theorem sixBits : ∀ (x a b c d e : Bool),
    ([x,a,b,c,d,e].map Bool.toNat).sum ≤ 4 →
    let (d, e) := cmp d e
    let (x, a) := cmp x a
    let (x, b) := cmp x b
    let (x, d) := cmp x d
    valid a b c d e = true ∧ x = false := by
  decide +kernel

private theorem six (x a b c d e : α) (nd : [x,a,b,c,d,e].Nodup) :
    ∃ gs : List (Gate α), gs.length = 4 ∧
      ∀ s : Finset α, s.card ≤ 4 →
        legal ⟨a,b,c,d,e⟩ (run gs s) ∧ Transfer [x,a,b,c,d,e] [a,b,c,d,e] s (run gs s) := by
  have distinct := nd
  simp at distinct
  let gs : List (Gate α) := [⟨d, e, by grind⟩,
    ⟨x, a, by grind⟩,
    ⟨x, b, by grind⟩,
    ⟨x, d, by grind⟩]
  refine ⟨gs, rfl, ?_⟩
  intro s hs
  have bound := (weight_le s _ nd).trans hs
  have aux := sixBits (bit s x) (bit s a) (bit s b) (bit s c) (bit s d) (bit s e) bound
  have hh : legal ⟨a,b,c,d,e⟩ (run gs s) ∧ bit (run gs s) x = false := by
    simpa [cmp, gs, legal, bit_step, distinct, Ne.symm] using aux
  refine ⟨hh.1, ?_⟩
  constructor
  · intro y hy
    apply unchanged
    simp [gs] at hy ⊢
    grind
  · intro y hy ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ho
    grind

private theorem addBits : ∀ (a b c d e f g : Bool),
    ([a,b,c,d,e,f,g].map Bool.toNat).sum ≤ 4 →
    valid a b c d e = true →
    let (f, g) := cmp f g
    let (a, c) := cmp a c
    let (a, e) := cmp a e
    let (a, f) := cmp a f
    let (b, d) := cmp b d
    let (b, f) := cmp b f
    valid c d e f g = true ∧ a = false ∧ b = false := by
  decide +kernel

private theorem add (a b c d e f g : α) (nd : [a,b,c,d,e,f,g].Nodup) :
    ∃ gs : List (Gate α), gs.length = 6 ∧
      ∀ s : Finset α, s.card ≤ 4 → legal ⟨a,b,c,d,e⟩ s →
        legal ⟨c,d,e,f,g⟩ (run gs s) ∧ Transfer [a,b,c,d,e,f,g] [c,d,e,f,g] s (run gs s) := by
  have distinct := nd
  simp at distinct
  let gs : List (Gate α) := [⟨f, g, by grind⟩,
    ⟨a, c, by grind⟩,
    ⟨a, e, by grind⟩,
    ⟨a, f, by grind⟩,
    ⟨b, d, by grind⟩,
    ⟨b, f, by grind⟩]
  refine ⟨gs, rfl, ?_⟩
  intro s hs pre0
  have bound := (weight_le s _ nd).trans hs
  have aux := addBits (bit s a) (bit s b) (bit s c) (bit s d) (bit s e) (bit s f) (bit s g) bound pre0
  have hh : legal ⟨c,d,e,f,g⟩ (run gs s) ∧ bit (run gs s) a = false ∧ bit (run gs s) b = false := by
    simpa [cmp, gs, legal, bit_step, distinct, Ne.symm] using aux
  refine ⟨hh.1, ?_⟩
  constructor
  · intro y hy
    apply unchanged
    simp [gs] at hy ⊢
    grind
  · intro y hy ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ho
    grind

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem mergeBits : ∀ (a b c d e f g h i j : Bool),
    ([a,b,c,d,e,f,g,h,i,j].map Bool.toNat).sum ≤ 4 →
    valid a b c d e = true →
    valid f g h i j = true →
    let (f, d) := cmp f d
    let (j, a) := cmp j a
    let (c, h) := cmp c h
    let (e, b) := cmp e b
    let (a, d) := cmp a d
    let (f, c) := cmp f c
    let (j, h) := cmp j h
    let (b, i) := cmp b i
    let (e, j) := cmp e j
    let (g, a) := cmp g a
    let (b, c) := cmp b c
    let (a, j) := cmp a j
    let (g, c) := cmp g c
    let (a, c) := cmp a c
    valid d i j c h = true ∧ a = false ∧ b = false ∧ e = false ∧ f = false ∧ g = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem merge (a b c d e f g h i j : α) (nd : [a,b,c,d,e,f,g,h,i,j].Nodup) :
    ∃ gs : List (Gate α), gs.length = 14 ∧
      ∀ s : Finset α, s.card ≤ 4 → legal ⟨a,b,c,d,e⟩ s → legal ⟨f,g,h,i,j⟩ s →
        legal ⟨d,i,j,c,h⟩ (run gs s) ∧ Transfer [a,b,c,d,e,f,g,h,i,j] [d,i,j,c,h] s (run gs s) := by
  have distinct := nd
  simp at distinct
  let gs : List (Gate α) := [⟨f, d, by grind⟩,
    ⟨j, a, by grind⟩,
    ⟨c, h, by grind⟩,
    ⟨e, b, by grind⟩,
    ⟨a, d, by grind⟩,
    ⟨f, c, by grind⟩,
    ⟨j, h, by grind⟩,
    ⟨b, i, by grind⟩,
    ⟨e, j, by grind⟩,
    ⟨g, a, by grind⟩,
    ⟨b, c, by grind⟩,
    ⟨a, j, by grind⟩,
    ⟨g, c, by grind⟩,
    ⟨a, c, by grind⟩]
  refine ⟨gs, rfl, ?_⟩
  intro s hs pre0 pre1
  have bound := (weight_le s _ nd).trans hs
  have aux := mergeBits (bit s a) (bit s b) (bit s c) (bit s d) (bit s e) (bit s f) (bit s g) (bit s h) (bit s i) (bit s j) bound pre0 pre1
  have hh : legal ⟨d,i,j,c,h⟩ (run gs s) ∧ bit (run gs s) a = false ∧ bit (run gs s) b = false ∧ bit (run gs s) e = false ∧ bit (run gs s) f = false ∧ bit (run gs s) g = false := by
    simpa [cmp, gs, legal, bit_step, distinct, Ne.symm] using aux
  refine ⟨hh.1, ?_⟩
  constructor
  · intro y hy
    apply unchanged
    simp [gs] at hy ⊢
    grind
  · intro y hy ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ho
    grind

private theorem finishBits : ∀ (a b c d e : Bool),
    ([a,b,c,d,e].map Bool.toNat).sum ≤ 4 →
    let (a, _) := cmp a b
    let (a, _) := cmp a e
    let (a, _) := cmp a c
    let (a, _) := cmp a d
    a = false := by
  decide +kernel

private theorem finish (a b c d e : α) (nd : [a,b,c,d,e].Nodup) :
    ∃ gs : List (Gate α), gs.length = 4 ∧
      ∀ s : Finset α, s.card ≤ 4 →
        Transfer [a,b,c,d,e] [b,c,d,e] s (run gs s) := by
  have distinct := nd
  simp at distinct
  let gs : List (Gate α) := [⟨a, b, by grind⟩,
    ⟨a, e, by grind⟩,
    ⟨a, c, by grind⟩,
    ⟨a, d, by grind⟩]
  refine ⟨gs, rfl, ?_⟩
  intro s hs
  have bound := (weight_le s _ nd).trans hs
  have aux := finishBits (bit s a) (bit s b) (bit s c) (bit s d) (bit s e) bound
  have hh : bit (run gs s) a = false := by
    simpa [cmp, gs, bit_step, distinct, Ne.symm] using aux
  constructor
  · intro y hy
    apply unchanged
    simp [gs] at hy ⊢
    grind
  · intro y hy ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ho
    grind

private theorem Transfer.chain {l m n : List α} {s t u : Finset α}
    (st : Transfer l m s t) (tu : Transfer m n t u) (sub : m ⊆ l) :
    Transfer l n s u := by
  constructor
  · intro i hi
    exact (tu.outside i (fun h => hi (sub h))).trans (st.outside i hi)
  · intro i hi ho
    by_cases hm : i ∈ m
    · exact tu.dropped i hm ho
    · exact (tu.outside i hm).trans (st.dropped i hi hm)

private theorem Transfer.join {l m l' m' : List α} {s t u : Finset α}
    (st : Transfer l l' s t) (tu : Transfer m m' t u) (dis : l.Disjoint m) :
    Transfer (l ++ m) (l' ++ m') s u := by
  constructor
  · intro i hi
    rw [List.mem_append, not_or] at hi
    exact (tu.outside i hi.2).trans (st.outside i hi.1)
  · intro i hi ho
    rw [List.mem_append, not_or] at ho
    rcases List.mem_append.mp hi with h | h
    · exact (tu.outside i (List.disjoint_left.mp dis h)).trans (st.dropped i h ho.1)
    · exact tu.dropped i h ho.2

private theorem legal_copy (F : State α) (s t : Finset α)
    (h : ∀ i ∈ wires F, bit t i = bit s i) (pre : legal F s) : legal F t := by
  unfold legal
  rw [h F.a (by simp [wires]), h F.b (by simp [wires]), h F.c (by simp [wires]),
    h F.d (by simp [wires]), h F.e (by simp [wires])]
  exact pre

private theorem combine {l m : List α} {F G : State α} {xs ys : List (Gate α)}
    (h1 : Built l F xs) (h2 : Built m G ys) (nd : (l ++ m).Nodup) :
    ∃ H gs, Built (l ++ m) H gs := by
  have dis : l.Disjoint m := List.disjoint_left.mpr fun _ hi hj =>
    (List.nodup_append.mp nd).2.2 _ hi _ hj rfl
  have hfg : (wires F ++ wires G).Nodup := h1.nodup.append h2.nodup
    (List.disjoint_left.mpr fun _ hi hj => List.disjoint_left.mp dis (h1.sub hi) (h2.sub hj))
  have sub : wires F ++ wires G ⊆ l ++ m := by
    intro x hx
    rcases List.mem_append.mp hx with hl | hr
    · exact List.mem_append.mpr (.inl (h1.sub hl))
    · exact List.mem_append.mpr (.inr (h2.sub hr))
  obtain ⟨a,b,c,d,e⟩ := F
  obtain ⟨f,g,h,i,j⟩ := G
  obtain ⟨zs, sz, zgood⟩ := merge a b c d e f g h i j hfg
  refine ⟨⟨d,i,j,c,h⟩, xs ++ ys ++ zs, ?_, ?_, ?_, ?_⟩
  · apply List.Subset.trans _ sub
    simp [wires]
  · simp [wires] at hfg ⊢
    grind
  · have := h1.size
    have := h2.size
    simp only [List.length_append]
    omega
  · intro s hs
    simp only [run_append]
    obtain ⟨ok1,tr1⟩ := h1.good s hs
    obtain ⟨ok2,tr2⟩ := h2.good (run xs s) (by simpa using hs)
    have ok1' := legal_copy _ _ _ (fun t ht =>
      tr2.outside t (List.disjoint_left.mp dis (h1.sub ht))) ok1
    obtain ⟨ok3,tr3⟩ := zgood (run ys (run xs s)) (by simpa using hs) ok1' ok2
    exact ⟨ok3, (tr1.join tr2 dis).chain tr3 sub⟩

private theorem grow {l : List α} {F : State α} {xs : List (Gate α)}
    (h : Built l F xs) (f g : α) (nd : (l ++ [f,g]).Nodup) :
    ∃ H gs, Built (l ++ [f,g]) H gs := by
  have dis : l.Disjoint [f,g] := List.disjoint_left.mpr fun _ hi hj =>
    (List.nodup_append.mp nd).2.2 _ hi _ hj rfl
  have hfg : (wires F ++ [f,g]).Nodup := h.nodup.append nd.of_append_right
    (List.disjoint_left.mpr fun _ hi => List.disjoint_left.mp dis (h.sub hi))
  have sub : wires F ++ [f,g] ⊆ l ++ [f,g] := by
    intro x hx
    rcases List.mem_append.mp hx with hl | hr
    · exact List.mem_append.mpr (.inl (h.sub hl))
    · exact List.mem_append.mpr (.inr hr)
  obtain ⟨a,b,c,d,e⟩ := F
  obtain ⟨ys, sz, ygood⟩ := add a b c d e f g hfg
  refine ⟨⟨c,d,e,f,g⟩, xs ++ ys, ?_, ?_, ?_, ?_⟩
  · apply List.Subset.trans _ sub
    simp [wires]
  · simp [wires] at hfg ⊢
    grind
  · have := h.size
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro s hs
    simp only [run_append]
    obtain ⟨ok,tr⟩ := h.good s hs
    have untouched : Transfer [f,g] [f,g] (run xs s) (run xs s) :=
      ⟨fun _ _ => rfl, fun _ hi ho => (ho hi).elim⟩
    obtain ⟨ok',tr'⟩ := ygood (run xs s) (by simpa using hs) ok
    exact ⟨ok', (tr.join untouched dis).chain tr' sub⟩

private theorem small (l : List α) (nd : l.Nodup) (hl : l.length = 5 ∨ l.length = 6) :
    ∃ F gs, Built l F gs := by
  rcases l with _ | ⟨a,l⟩
  · simp at hl
  rcases l with _ | ⟨b,l⟩
  · simp at hl
  rcases l with _ | ⟨c,l⟩
  · simp at hl
  rcases l with _ | ⟨d,l⟩
  · simp at hl
  rcases l with _ | ⟨e,l⟩
  · simp at hl
  rcases l with _ | ⟨f,l⟩
  · obtain ⟨gs,sz,ok⟩ := five a b c d e nd
    exact ⟨⟨a,b,c,d,e⟩,gs, fun _ h => h, nd, by simp [sz], ok⟩
  rcases l with _ | ⟨g,l⟩
  · obtain ⟨gs,sz,ok⟩ := six a b c d e f nd
    exact ⟨⟨b,c,d,e,f⟩,gs, fun _ h => List.mem_cons_of_mem _ h,
      (List.nodup_cons.mp nd).2, by simp [sz], ok⟩
  · simp only [List.length_cons] at hl
    omega

private theorem grow_two {l m : List α} {F : State α} {xs : List (Gate α)}
    (h : Built l F xs) (nd : (l ++ m).Nodup) (hm : m.length = 2) :
    ∃ H gs, Built (l ++ m) H gs := by
  rcases m with _ | ⟨f,m⟩
  · simp at hm
  rcases m with _ | ⟨g,m⟩
  · simp at hm
  have he : m = [] := by simpa using hm
  subst m
  exact grow h f g nd

private theorem build (k : Nat) : ∀ l : List α, l.length = k → l.Nodup → 5 ≤ k →
    ∃ F gs, Built l F gs := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l hl nd low
    by_cases hbase : k ≤ 6
    · exact small l nd (by omega)
    let split := if k < 10 then k-2 else k/2
    have left : 5 ≤ split ∧ split < k := by unfold split; split <;> omega
    have right : k-split = 2 ∨ 5 ≤ k-split := by unfold split; split <;> omega
    let a := l.take split
    let b := l.drop split
    have hab : a ++ b = l := List.take_append_drop _ _
    have nd' : (a ++ b).Nodup := hab.symm ▸ nd
    have ha : a.length = split := by simp [a, hl, Nat.min_eq_left left.2.le]
    have hb : b.length = k-split := by simp [b, hl]
    obtain ⟨F,xs,hx⟩ := ih split left.2 a ha nd'.of_append_left left.1
    rw [← hab]
    rcases right with right | right
    · exact grow_two hx nd' (hb.trans right)
    · obtain ⟨G,ys,hy⟩ := ih (k-split) (by omega) b hb nd'.of_append_right right
      exact combine hx hy nd'

end Upper

open Upper

/-- Existence of a comparator network selecting the four largest values in the binary model. -/
theorem upper (n : ℕ) (hn : 6 ≤ n) :
    ∃ (gs : List (Gate (Fin n))) (out : Finset (Fin n)),
      Selects gs out ∧ gs.length = 3*n-10 := by
  obtain ⟨⟨a,b,c,d,e⟩,gs,h⟩ := build n (List.finRange n)
    List.length_finRange (List.nodup_finRange n) (by omega)
  obtain ⟨ys,sz,good⟩ := finish a b c d e h.nodup
  refine ⟨gs ++ ys, [b,c,d,e].toFinset, ⟨?_,?_⟩,?_⟩
  · exact List.toFinset_card_of_nodup (List.nodup_cons.mp h.nodup).2
  · intro s hs j hj
    obtain ⟨_,st⟩ := h.good s hs
    have tu := good (run gs s) (by simpa using hs)
    simp only [run_append] at hj
    by_contra ho
    rw [List.mem_toFinset] at ho
    have hh := (st.chain tu h.sub).dropped j (List.mem_finRange j) ho
    simp [bit, hj] at hh
  · have hsize := h.size
    simp only [List.length_finRange] at hsize
    simp only [List.length_append]
    omega

#print axioms upper

end TopK
