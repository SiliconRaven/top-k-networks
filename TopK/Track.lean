import TopK.Witness

namespace TopK
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {p q : State α} {g : Gate α} {x y a b c d e i : α} {s t : Finset α}

/-- Follow the OR at nonroots, but at an exit keep following the AND. -/
def move (p : State α) (g : Gate α) (d : α) :=
  if d = g.lo ∧ p.w g.hi ≠ 1 then g.hi else d

def Hit (p : State α) (d a b : α) :=
  ∀ x, At p a x → ∃ s : Finset α, s.card ≤ 3 ∧ x ∈ s ∧ (∃ y ∈ s, At p b y) ∧ d ∈ p.val s

def Span (p : State α) (d a b : α) := Hit p d a b ∧ Hit p d b a

def Tracked (p : State α) (d a b c : α) :=
  Span p d a b ∧ (p.w d = 3 ∨ (p.w d = 2 ∧ Tag p d c))

theorem Hit.roots (h : Hit p d a b) (ha : p.w a=1) (hi : p.w i=1) :
    Together p {a,b,d,i} := by
  obtain ⟨x,hx⟩ := root_at ha
  obtain ⟨z,hz⟩ := root_at hi
  obtain ⟨s,sz,xs,⟨y,ys,hy⟩,ds⟩ := h x hx
  have sz' : (insert z s).card ≤ 4 := (card_insert_le _ _).trans (by omega)
  exact together4 sz' (hx.lit (mem_insert_of_mem xs)) (hy.lit (mem_insert_of_mem ys))
    (p.mono (subset_insert _ _) ds) (hz.lit (mem_insert_self ..))

private theorem overlap3 (sz : s.card ≤ 3) (ts : t.card=2) (xs : x ∈ s) (xt : x ∈ t)
    (al : a ∈ p.val s) (bl : b ∈ p.val s) (dl : d ∈ p.val s) (el : e ∈ p.val t) :
    Together p {a,b,d,e} := by
  have bound : (s ∪ t).card ≤ 4 := by
    have := card_union_add_card_inter s t
    have non : 0 < (s ∩ t).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xs,xt⟩⟩
    omega
  exact together4 bound (p.mono subset_union_left al) (p.mono subset_union_left bl)
    (p.mono subset_union_left dl) (p.mono subset_union_right el)

theorem Hit.overlap (h : Hit p d a b) (te : Tag p e a) : Together p {a,b,d,e} := by
  obtain ⟨t,ht⟩ := te
  obtain ⟨x,xt⟩ := card_pos.mp (show 0<t.card by rw [ht.1]; decide)
  have hx := ht.2.2 x xt
  obtain ⟨s,sz,xs,⟨y,ys,hy⟩,ds⟩ := h x hx
  exact overlap3 sz ht.1 xs xt (hx.lit xs) (hy.lit ys) ds ht.2.1

theorem Hit.wide (h : Hit p d a b) (we : Wide p e b) (ha : p.w a=1) :
    Together p {a,b,d,e} := by
  obtain ⟨x,hx⟩ := root_at ha
  obtain ⟨s,sz,xs,⟨y,ys,hy⟩,ds⟩ := h x hx
  obtain ⟨t,ht,yt⟩ := we y hy
  exact overlap3 sz ht.1 ys yt (hx.lit xs) (hy.lit ys) ds ht.2.1

theorem Turn.threeDead (_tr : Turn p g q) (ok : Gain p g q) (h : p.w g.lo=3) :
    q.w g.lo=5 := by
  have := q.bound g.lo
  unfold Gain level at ok
  split_ifs at ok <;> omega

theorem Turn.twoExit (tr : Turn p g q) (ok : Gain p g q)
    (h : p.w g.lo=2) (r : p.w g.hi=1) : q.w g.lo=3 := by
  have := tr.sum
  unfold Gain level at ok
  split_ifs at ok <;> omega

theorem Turn.deadNoTogether (tr : Turn p g q) (dead : q.w g.lo=5)
    (lit : Together p s) (l : g.lo ∈ s) (h : g.hi ∈ s) : False := by
  obtain ⟨t,sz,sub⟩ := lit
  have h' : g.lo ∈ q.val t := by rw [tr.val, mem_step_lo]; exact ⟨sub l,sub h⟩
  have := q.below h'
  omega

theorem Tag.noExit (tag : Tag p d a) (hd : p.w d=2) (tr : Turn p g q)
    (ok : Gain p g q) (lo : g.lo=d) : g.hi ≠ a := by
  intro hi
  have up := tr.twoExit ok (by rw [lo,hd]) (by rw [hi,tag_root tag])
  obtain ⟨s,hs⟩ := tag
  have lit : g.lo ∈ q.val s := by
    rw [tr.val,mem_step_lo,lo,hi]
    exact ⟨hs.2.1,hs.lit⟩
  have := q.below lit
  have := hs.1
  omega

private theorem move_or (no : ¬(g.lo=d ∧ p.w g.hi=1)) :
    move p g d = if d=g.lo then g.hi else d := by
  by_cases lo : d=g.lo
  · have hi : p.w g.hi≠1 := fun h => no ⟨lo.symm,h⟩
    simp [move,lo,hi]
  · simp [move,lo]

theorem Hit.step (h : Hit p d a b) (tr : Turn p g q) (stable : p.roots=q.roots)
    (exit : g.lo=d → p.w g.hi=1 → g.hi=a ∨ g.hi=b) : Hit q (move p g d) a b := by
  intro x hx
  have xp := (tr.at_iff stable).mp hx
  obtain ⟨s,sz,xs,⟨y,ys,hy⟩,ds⟩ := h x xp
  refine ⟨s,sz,xs,⟨y,ys,(tr.at_iff stable).mpr hy⟩,?_⟩
  by_cases out : g.lo=d ∧ p.w g.hi=1
  · obtain ⟨lo,hi⟩ := out
    have m : move p g d = g.lo := by simp [move,hi,lo]
    rw [m, tr.val, mem_step_lo,lo]
    rcases exit lo hi with e | e
    · exact ⟨ds,e.symm ▸ xp.lit xs⟩
    · exact ⟨ds,e.symm ▸ hy.lit ys⟩
  · rw [move_or out]
    exact tr.orLit ds

theorem Tag.step (tag : Tag p d a) (tr : Turn p g q) (stable : p.roots=q.roots)
    (ne : ¬(g.lo=d ∧ p.w g.hi=1)) : Tag q (move p g d) a := by
  have root : a ∈ p.roots := mem_filter.mpr ⟨mem_univ _,tag_root tag⟩
  rw [stable] at root
  rw [move_or ne]
  exact tr.tag (mem_filter.mp root).2 tag

theorem Turn.doubleStay (tr : Turn p g q) (hd : p.w d=2)
    (ne : ¬(g.lo=d ∧ p.w g.hi=1)) : q.w (move p g d)=2 := by
  rw [move_or ne]
  split
  · rename_i lo
    subst d
    rw [tr.hi]
    have := tr.order
    have := p.pos g.hi
    have : p.w g.hi≠1 := fun hi => ne ⟨rfl,hi⟩
    omega
  · rename_i lo
    rw [tr.other lo,hd]

theorem Wide.step (w : Wide p d a) (hd : p.w d=2) (tr : Turn p g q) (_ok : Gain p g q)
    (stable : p.roots=q.roots) (ne : ¬(g.lo=d ∧ p.w g.hi=1)) :
    q.w (move p g d)=2 ∧ Wide q (move p g d) a := by
  refine ⟨tr.doubleStay hd ne,?_⟩
  rw [move_or ne]
  exact tr.wide_step stable w

private theorem exitLit (tr : Turn p g q) (lo : g.lo=d) (hi : g.hi=b)
    (lit : d ∈ p.val s) (hx : At p b x) : d ∈ q.val (insert x s) := by
  rw [← lo, tr.val, mem_step_lo,lo,hi]
  exact ⟨p.mono (subset_insert _ _) lit,hx.lit (mem_insert_self ..)⟩

theorem Tag.exitHit (tag : Tag p d a) (hd : p.w d=2) (tr : Turn p g q)
    (lo : g.lo=d) (hi : g.hi=b) : Hit q d b a := by
  have stable := tr.sameRoots (by rw [lo,hd]; decide)
  intro x hx
  obtain ⟨s,hs⟩ := tag
  obtain ⟨y,ys⟩ := card_pos.mp (show 0<s.card by rw [hs.1]; decide)
  have sz : (insert x s).card ≤ 3 := (card_insert_le _ _).trans (by rw [hs.1])
  exact ⟨insert x s,sz,mem_insert_self ..,⟨y,mem_insert_of_mem ys,
    (tr.at_iff stable).mpr (hs.2.2 y ys)⟩,exitLit tr lo hi hs.2.1 ((tr.at_iff stable).mp hx)⟩

theorem Wide.exit (w : Wide p d a) (hd : p.w d=2) (ha : p.w a=1)
    (tr : Turn p g q) (ok : Gain p g q) (lo : g.lo=d) (hi : g.hi=b)
    (hb : p.w b=1) : Tracked q d a b c := by
  have stable := tr.sameRoots (by rw [lo,hd]; decide)
  have weight := tr.twoExit ok (by rw [lo,hd]) (by rw [hi,hb])
  rw [lo] at weight
  refine ⟨⟨?_,(w.tag ha).exitHit hd tr lo hi⟩,.inl weight⟩
  intro x hx
  obtain ⟨s,hs,xs⟩ := w x ((tr.at_iff stable).mp hx)
  obtain ⟨y,hy⟩ := root_at hb
  have sz : (insert y s).card ≤ 3 := (card_insert_le _ _).trans (by rw [hs.1])
  exact ⟨insert y s,sz,mem_insert_of_mem xs,⟨y,mem_insert_self ..,(tr.at_iff stable).mpr hy⟩,
    exitLit tr lo hi hs.2.1 hy⟩

theorem Rules.noTracked (hr : Rules p a) (hb : p.w b=1)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (h : Tracked p d a b c) : False := by
  obtain ⟨⟨forward,backward⟩, heavy|⟨dual,tag⟩⟩ := h
  · apply hr.heavy b d hb ab.symm heavy
    · exact fun _ hi => forward.roots hr.root hi
    · intro e _ t
      rcases t with ha | hb
      · exact forward.overlap ha
      · rw [insert_comm]
        exact backward.overlap hb
  · exact hr.carrier b c d hb ab.symm ac.symm bc.symm dual tag
      (fun _ _ _ t => forward.overlap t)

private theorem whichRoot (roots : p.roots={a,b,c}) (hi : p.w i=1) :
    i=a ∨ i=b ∨ i=c := by
  have m : i ∈ p.roots := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [roots] at m
  simpa using m

theorem Tracked.allowed (h : Tracked p d a b c) (tr : Turn p g q) (ok : Gain p g q)
    (roots : p.roots = {a,b,c}) (lo : g.lo=d) (hi : p.w g.hi=1) : g.hi=a ∨ g.hi=b := by
  rcases h.2 with heavy|⟨dual,tag⟩
  · have dead := tr.threeDead ok (by rw [lo,heavy])
    have sz := tr.sum
    rw [dead,lo,heavy,hi] at sz
    omega
  · exact (whichRoot roots hi).imp_right (fun h' => h'.resolve_right (tag.noExit dual tr ok lo))

/-- If a three-weight carrier meets a double, the double cannot have
either of the colors that supply the carrier's three-point witnesses. -/
private theorem onlyThird (h : Span p g.lo a b) (tr : Turn p g q) (ok : Gain p g q)
    (roots : p.roots={a,b,c}) (lo : p.w g.lo=3) (hi : p.w g.hi=2) :
    Tag p g.hi c := by
  obtain ⟨z,tz⟩ := tag_exists p hi
  rcases whichRoot roots (tag_root tz) with za | zb | zc
  · subst z
    exact (tr.deadNoTogether (tr.threeDead ok lo) (h.1.overlap tz) (by simp) (by simp)).elim
  · subst z
    exact (tr.deadNoTogether (tr.threeDead ok lo) (h.2.overlap tz) (by simp) (by simp)).elim
  · subst z
    exact tz

/-- The carrier stays heavy, or it picks up the third color and cannot
exit via that color. Thus it never loses either family of witnesses. -/
theorem Tracked.step (h : Tracked p d a b c) (tr : Turn p g q) (ok : Gain p g q)
    (stable : p.roots=q.roots) (roots : p.roots={a,b,c}) (_ab : a≠b) (_ac : a≠c) (_bc : b≠c) :
    Tracked q (move p g d) a b c := by
  have ex := h.allowed tr ok roots
  refine ⟨⟨h.1.1.step tr stable ex,h.1.2.step tr stable (fun l r => (ex l r).symm)⟩,?_⟩
  rcases h.2 with heavy | ⟨dual,tag⟩
  · by_cases lo : d=g.lo
    · subst d
      have dd := tr.threeDead ok heavy
      have ord := tr.order
      have sum := tr.sum
      have ne : p.w g.hi ≠ 1 := by omega
      have dst : move p g g.lo = g.hi := by simp [move,ne]
      rw [dst,tr.hi]
      by_cases hi : p.w g.hi=3
      · exact .inl hi
      · have dbl : p.w g.hi=2 := by omega
        have tag := onlyThird h.1 tr ok roots heavy dbl
        have kept := tag.step tr stable (fun e => g.ne e.1)
        rw [show move p g g.hi=g.hi by simp [move,g.ne.symm]] at kept
        exact .inr ⟨dbl,kept⟩
    · have dst : move p g d=d := by simp [move,lo]
      rw [dst,tr.other lo]
      exact .inl heavy
  · by_cases exit : g.lo=d ∧ p.w g.hi=1
    · have dst : move p g d=g.lo := by simp [move,exit.1,exit.2]
      rw [dst]
      exact .inl (tr.twoExit ok (by rw [exit.1,dual]) exit.2)
    · exact .inr ⟨tr.doubleStay dual exit,tag.step tr stable exit⟩

end TopK
