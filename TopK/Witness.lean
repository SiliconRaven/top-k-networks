import TopK.Rules
import TopK.History

namespace TopK
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]
variable {p q : State α} {g : Gate α} {gs : List (Gate α)} {clean : Bool}
variable {x y a b c d e : α} {s t : Finset α}

theorem at_exists (p : State α) (x : α) : ∃ a, At p a x := by
  have h : 0 < (p.val {x}).card := by simp [p.card]
  exact card_pos.mp h

theorem at_unique (ha : At p a x) (hb : At p b x) : a = b := by
  have h : (p.val {x}).card ≤ 1 := by simp [p.card]
  exact card_le_one.mp h a ha b hb

theorem at_root (ha : At p a x) : p.w a = 1 := by
  have lo := p.pos a
  have hi := p.below ha
  rw [card_singleton] at hi
  omega

theorem root_at (h : p.w a = 1) : ∃ x, At p a x := by
  obtain ⟨r,hr,lit⟩ := p.witness (i := a) (by omega)
  obtain ⟨x,rfl⟩ := card_eq_one.mp (hr.trans h)
  exact ⟨x,lit⟩

theorem At.lit (h : At p a x) (hx : x ∈ s) : a ∈ p.val s :=
  p.mono (singleton_subset_iff.mpr hx) h

theorem Pair.lit (h : Pair p d a s) : a ∈ p.val s := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by rw [h.1]; decide)
  exact (h.2.2 x hx).lit hx

theorem tag_root (h : Tag p d a) : p.w a = 1 := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by rw [hs.1]; decide)
  exact at_root (hs.2.2 x hx)

/-- Every two-point witness of a double belongs to one root. -/
theorem pair_exists (hd : p.w d=2) (hs : s.card=2) (lit : d ∈ p.val s) :
    ∃ a, Pair p d a s := by
  have card : ((p.val s).erase d).card = 1 := by
    rw [card_erase_of_mem lit, p.card, hs]
  obtain ⟨a,ha⟩ := card_eq_one.mp card
  refine ⟨a,hs,lit,?_⟩
  intro x hx
  obtain ⟨b,hb⟩ := at_exists p x
  have ne : b ≠ d := by intro eq; have := at_root hb; subst b; omega
  have hm : b ∈ (p.val s).erase d := mem_erase.mpr ⟨ne,hb.lit hx⟩
  rw [ha] at hm
  exact mem_singleton.mp hm ▸ hb

theorem tag_exists (p : State α) (hd : p.w d=2) : ∃ a, Tag p d a := by
  obtain ⟨s,hs,lit⟩ := p.witness (i := d) (by omega)
  obtain ⟨a,h⟩ := pair_exists hd (hs.trans hd) lit
  exact ⟨a,s,h⟩

theorem Wide.tag (h : Wide p d a) (root : p.w a=1) : Tag p d a := by
  obtain ⟨x,hx⟩ := root_at root
  obtain ⟨s,hs,_⟩ := h x hx
  exact ⟨s,hs⟩

theorem Together.sub (h : Together p s) (ht : t ⊆ s) : Together p t := by
  obtain ⟨u,sz,cover⟩ := h
  exact ⟨u,sz,ht.trans cover⟩

theorem together4 (size : s.card ≤ 4) (a' : a ∈ p.val s) (b' : b ∈ p.val s)
    (c' : c ∈ p.val s) (d' : d ∈ p.val s) : Together p {a,b,c,d} :=
  ⟨s,size,insert_subset a' (insert_subset b' (insert_subset c' (singleton_subset_iff.mpr d')))⟩

theorem four_roots (ha : p.w a=1) (hb : p.w b=1) (hc : p.w c=1) (hd : p.w d=1) :
    Together p {a,b,c,d} := by
  obtain ⟨w,hw⟩ := root_at ha
  obtain ⟨x,hx⟩ := root_at hb
  obtain ⟨y,hy⟩ := root_at hc
  obtain ⟨z,hz⟩ := root_at hd
  let r : Finset α := {w,x,y,z}
  have sz : r.card ≤ 4 := by
    have := card_insert_le w ({x,y,z} : Finset α)
    have := card_insert_le x ({y,z} : Finset α)
    have := card_insert_le y ({z} : Finset α)
    have := card_singleton z
    unfold r
    omega
  exact together4 sz (hw.lit (by simp [r])) (hx.lit (by simp [r]))
    (hy.lit (by simp [r])) (hz.lit (by simp [r]))

theorem Tag.roots (tag : Tag p d a) (hb : p.w b=1) (hc : p.w c=1) :
    Together p {a,b,c,d} := by
  obtain ⟨s,hs⟩ := tag
  obtain ⟨x,hx⟩ := root_at hb
  obtain ⟨y,hy⟩ := root_at hc
  let r := insert x (insert y s)
  have sub : s ⊆ r := (subset_insert _ _).trans (subset_insert _ _)
  have sz : r.card ≤ 4 := by
    have := card_insert_le x (insert y s)
    have := card_insert_le y s
    have := hs.1
    unfold r
    omega
  exact together4 sz (p.mono sub hs.lit) (hx.lit (by simp [r])) (hy.lit (by simp [r]))
    (p.mono sub hs.2.1)

theorem Tag.both (hd : Tag p d a) (he : Tag p e b) : Together p {a,b,d,e} := by
  obtain ⟨s,hs⟩ := hd
  obtain ⟨t,ht⟩ := he
  have sz : (s ∪ t).card ≤ 4 := by
    have := card_union_le s t
    have := hs.1
    have := ht.1
    omega
  exact together4 sz (p.mono subset_union_left hs.lit) (p.mono subset_union_right ht.lit)
    (p.mono subset_union_left hs.2.1) (p.mono subset_union_right ht.2.1)

theorem Pair.overlap (hd : Pair p d a s) (he : Pair p e a t) (xs : x ∈ s) (xt : x ∈ t)
    (hb : p.w b=1) : Together p {a,b,d,e} := by
  obtain ⟨z,hz⟩ := root_at hb
  have sz : (insert z (s ∪ t)).card ≤ 4 := by
    have := card_union_add_card_inter s t
    have non : 0 < (s ∩ t).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xs,xt⟩⟩
    have := hd.1
    have := he.1
    have := card_insert_le z (s ∪ t)
    omega
  have l : s ⊆ insert z (s ∪ t) := subset_union_left.trans (subset_insert _ _)
  have r : t ⊆ insert z (s ∪ t) := subset_union_right.trans (subset_insert _ _)
  exact together4 sz (p.mono l hd.lit) (hz.lit (mem_insert_self ..)) (p.mono l hd.2.1)
    (p.mono r he.2.1)

theorem Wide.overlap (wd : Wide p d a) (te : Tag p e a) (r : p.w b=1) :
    Together p {a,b,d,e} := by
  obtain ⟨t,ht⟩ := te
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by rw [ht.1]; decide)
  obtain ⟨s,hs,hxs⟩ := wd x (ht.2.2 x hx)
  exact hs.overlap ht hxs hx r

theorem Turn.notLo (h : Turn p g q) (root : q.w a = 1) : a ≠ g.lo := by
  intro e
  subst a
  obtain ⟨x,hx⟩ := root_at root
  unfold At at hx
  rw [h.val, mem_step_lo] at hx
  exact g.ne (at_unique hx.1 hx.2)

theorem Turn.litOfNe (h : Turn p g q) (ne : a ≠ g.lo) (lit : a ∈ p.val s) :
    a ∈ q.val s := by
  rw [h.val]
  by_cases hi : a = g.hi
  · subst a
    exact (mem_step_hi _ _).2 (.inr lit)
  · exact (mem_step_other _ _ ne hi).2 lit

theorem Turn.orLit (h : Turn p g q) (lit : a ∈ p.val s) :
    (if a = g.lo then g.hi else a) ∈ q.val s := by
  split
  · rename_i e
    rw [h.val, mem_step_hi]
    exact .inl (e ▸ lit)
  · rename_i ne
    exact h.litOfNe ne lit

theorem Turn.lit (h : Turn p g q) (root : q.w a = 1) (lit : a ∈ p.val s) :
    a ∈ q.val s := h.litOfNe (h.notLo root) lit

theorem Turn.at (h : Turn p g q) (root : q.w a = 1) (hx : At p a x) : At q a x :=
  h.lit root hx

theorem Path.lit (h : Path clean p gs q) (root : q.w a = 1) (lit : a ∈ p.val s) :
    a ∈ q.val s := by
  induction h with
  | nil => exact lit
  | @cons p g q gs t tr _ tl ih =>
    have rb := tl.inc a
    have rp := q.pos a
    exact ih root (tr.lit (by omega) lit)

theorem Path.at (h : Path clean p gs q) (root : q.w a = 1) (hx : At p a x) : At q a x :=
  h.lit root hx

theorem Path.at_iff (h : Path clean p gs q) (stable : p.roots = q.roots) :
    At q a x ↔ At p a x := by
  have carry {b : α} (hb : At p b x) : At q b x := by
    have mem : b ∈ p.roots := mem_filter.mpr ⟨mem_univ b,at_root hb⟩
    rw [stable] at mem
    exact h.at (mem_filter.mp mem).2 hb
  constructor
  · intro ha
    obtain ⟨b,hb⟩ := at_exists p x
    exact at_unique (carry hb) ha ▸ hb
  · exact carry

theorem Turn.at_iff (h : Turn p g q) (stable : p.roots = q.roots) :
    At q a x ↔ At p a x :=
  (show Path false p [g] q from .cons h (by simp) (.nil q)).at_iff stable

theorem Turn.pair (h : Turn p g q) (root : q.w a = 1) (w : Pair p d a s) :
    Pair q (if d = g.lo then g.hi else d) a s :=
  ⟨w.1, h.orLit w.2.1, fun x hx => h.at root (w.2.2 x hx)⟩

theorem Turn.tag (h : Turn p g q) (root : q.w a = 1) (w : Tag p d a) :
    Tag q (if d = g.lo then g.hi else d) a := by
  obtain ⟨s,hs⟩ := w
  exact ⟨s,h.pair root hs⟩

theorem Turn.wide_step (h : Turn p g q) (stable : p.roots=q.roots) (w : Wide p d a) :
    Wide q (if d = g.lo then g.hi else d) a := by
  intro x hx
  obtain ⟨s,hs,hm⟩ := w x ((h.at_iff stable).mp hx)
  exact ⟨s,h.pair (at_root hx) hs,hm⟩

/-- At a root merger every cross pair lights its AND. -/
theorem Turn.cross (h : Turn p g q) (hx : At p g.lo x) (hy : At p g.hi y) :
    Pair q g.lo g.hi {x,y} := by
  have ne : x ≠ y := by
    intro e
    subst y
    exact g.ne (at_unique hx hy)
  refine ⟨card_pair ne, ?_, ?_⟩
  · rw [h.val, mem_step_lo]
    exact ⟨hx.lit (by simp),hy.lit (by simp)⟩
  · intro t ht
    unfold At
    rw [h.val, mem_step_hi]
    rcases mem_insert.mp ht with e | e
    · subst t; exact .inl hx
    · have := mem_singleton.mp e
      subst t; exact .inr hy

theorem Turn.wide (h : Turn p g q) (lo : p.w g.lo=1) : Wide q g.lo g.hi := by
  have hi : p.w g.hi=1 := by have := h.order; have := p.pos g.hi; omega
  intro x hx
  unfold At at hx
  rw [h.val, mem_step_hi] at hx
  rcases hx with hl | hr
  · obtain ⟨y,hy⟩ := root_at hi
    exact ⟨{x,y},h.cross hl hy,mem_insert_self ..⟩
  · obtain ⟨y,hy⟩ := root_at lo
    exact ⟨{y,x},h.cross hy hr,by simp⟩

end TopK
