import TopK.Track
import TopK.Alert
import TopK.Stable4
import TopK.Collide

namespace TopK
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

namespace Three
variable {p q t : State α} {g : Gate α} {gs : List (Gate α)}
variable {a b c d i x y : α}

private structure Frame (p : State α) (a b c : α) : Prop where
  roots : p.roots = {a,b,c}
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

private theorem Frame.root (F : Frame p a b c) (i : α) :
    p.w i = 1 ↔ i = a ∨ i = b ∨ i = c := by
  have e := congrArg (i ∈ ·) F.roots
  simpa using e.to_iff

private theorem Frame.A (F : Frame p a b c) : p.w a = 1 := (F.root _).2 (.inl rfl)
private theorem Frame.B (F : Frame p a b c) : p.w b = 1 := (F.root _).2 (.inr (.inl rfl))
private theorem Frame.C (F : Frame p a b c) : p.w c = 1 := (F.root _).2 (.inr (.inr rfl))

private theorem Frame.swap (F : Frame p a b c) : Frame p a c b :=
  ⟨by rw [F.roots, Finset.pair_comm b c], F.ac, F.ab, F.bc.symm⟩

private theorem Frame.roll (F : Frame p a b c) : Frame p b c a :=
  ⟨by rw [F.roots]; ext; simp; tauto, F.bc, F.ab.symm, F.ac.symm⟩

private theorem Frame.advance (F : Frame p a b c) (h : p.roots = q.roots) : Frame q a b c :=
  ⟨h.symm.trans F.roots, F.ab, F.ac, F.bc⟩

private theorem split_roots (tr : Turn p g q) (ok : Gain p g q)
    (tl : Path true q gs t) (e : p.roots = t.roots) :
    p.w g.lo ≠ 1 ∧ p.roots = q.roots ∧ q.roots = t.roots := by
  have nr : p.w g.lo ≠ 1 := by
    intro h
    have hm : g.lo ∈ p.roots := by simp [h]
    rw [e] at hm
    have := tl.rootsSub hm
    simp [(tr.merge ok h).2.1] at this
  exact ⟨nr, tr.sameRoots nr, (tr.sameRoots nr).symm.trans e⟩

private theorem no_tracked (path : Path true p gs t) (e : p.roots = t.roots)
    (F : Frame p a b c) (rules : Rules t a) (h : Tracked p d a b c) : False := by
  induction path generalizing d with
  | nil => exact Rules.noTracked rules F.B F.ab F.ac F.bc h
  | cons tr ok tail ih =>
    obtain ⟨_, fix, after⟩ := split_roots tr (ok rfl) tail e
    exact ih after (F.advance fix) rules (Tracked.step h tr (ok rfl) fix F.roots F.ab F.ac F.bc)

private theorem narrow (path : Path true p gs t) (e : p.roots = t.roots)
    (F : Frame p a b c) (rules : Rules t a) (hd : p.w d = 2) (w : Wide p d a) : False := by
  induction path generalizing d with
  | nil => exact rules.narrow d hd w
  | @cons p g q gs t tr ok tail ih =>
    have gain := ok rfl
    obtain ⟨_, fix, after⟩ := split_roots tr gain tail e
    by_cases exits : g.lo = d ∧ p.w g.hi = 1
    · rcases (F.root _).1 exits.2 with ha | hb | hc
      · exact Tag.noExit (w.tag F.A) hd tr gain exits.1 ha
      · exact no_tracked tail after (F.advance fix) rules
          (Wide.exit w hd F.A tr gain exits.1 hb F.B)
      · exact no_tracked tail after (F.swap.advance fix) rules
          (Wide.exit w hd F.A tr gain exits.1 hc F.C)
    obtain ⟨hd', w'⟩ := Wide.step w hd tr gain fix exits
    exact ih after (F.advance fix) rules hd' w'

-- Before its first outlet the carrier covers b. After the outlet
-- it carries joint signals from b,c and any return to weight 2 has tag a.
private def Active (p : State α) (a b c d : α) :=
  (p.w d = 2 ∧ Wide p d b) ∨ Tracked p d b c a

private theorem Active.small (h : Active p a b c d) : p.w d = 2 ∨ p.w d = 3 := by
  rcases h with ⟨hd,_⟩ | ⟨_, hd | ⟨hd,_⟩⟩
  · exact .inl hd
  · exact .inr hd
  · exact .inl hd

private theorem Active.advance (act : Active p a b c d) (tr : Turn p g q)
    (gain : Gain p g q) (fix : p.roots = q.roots) (F : Frame p a b c)
    (tail : Path true q gs t) (after : q.roots = t.roots) (rules : Rules t a) :
    Active q a b c (move p g d) := by
  rcases act with ⟨hd,w⟩ | h
  · by_cases exits : g.lo = d ∧ p.w g.hi = 1
    · have same : move p g d = d := by simp [move, exits.2]
      rw [same]
      rcases (F.root _).1 exits.2 with ha | hb | hc
      · have bad : Tracked q d b a c := Wide.exit w hd F.B tr gain exits.1 ha F.A
        exact (no_tracked tail after (F.advance fix) rules ⟨⟨bad.1.2, bad.1.1⟩, bad.2⟩).elim
      · exact (Tag.noExit (w.tag F.B) hd tr gain exits.1 hb).elim
      · exact .inr (Wide.exit w hd F.B tr gain exits.1 hc F.C)
    exact .inl (Wide.step w hd tr gain fix exits)
  exact .inr (Tracked.step h tr gain fix F.roll.roots F.bc F.ab.symm F.ac.symm)

private def Foreign (p : State α) (a d : α) :=
  ∀ i x, p.w i = 2 → i ≠ d → Tag p i x → x = a

private theorem forbidden (F : Frame p a b c) (act : Active p a b c d)
    (no : ∀ s, ¬Alert3 p a d s) (hi : p.w i=2) (ne : i ≠ d)
    (test : Together p {b,c,d,i}) : False := by
  obtain ⟨s,hs,lit⟩ := test
  have hd := act.small
  have diff {x : α} (rt : p.w x=1) : x ≠ d ∧ x ≠ i := by
    constructor <;> intro he <;> rw [he] at rt <;> omega
  have D := diff F.A
  have B := diff F.B
  have C := diff F.C
  have four : ({b,c,d,i} : Finset α).card = 4 := by
    simp [F.bc, B.1, B.2, C.1, C.2, ne.symm]
  have eq : p.val s = {b,c,d,i} :=
    (eq_of_subset_of_card_le lit (by rw [p.card, four]; exact hs)).symm
  apply no s
  refine ⟨by rw [← p.card, eq, four], by simp [eq, F.ab, F.ac, D.1, D.2], ?_, by simp [eq], ?_⟩
  · rw [F.roots, eq]
    intro x hx
    simp only [mem_erase, mem_insert, mem_singleton] at *
    tauto
  intro x hx hw
  rw [eq] at hx
  simp only [mem_insert, mem_singleton] at hx
  have := F.B
  have := F.C
  rcases hx with rfl | rfl | rfl | rfl <;> omega

private theorem no_foreign (F : Frame p a b c) (act : Active p a b c d)
    (no : ∀ s, ¬Alert3 p a d s) : Foreign p a d := by
  intro i x hi ne tag
  rcases (F.root x).1 (tag_root tag) with ha | hb | hc
  · exact ha
  · subst x
    exfalso
    apply forbidden F act no hi ne
    rcases act with ⟨_,w⟩ | h
    · exact w.overlap tag F.C
    exact Hit.overlap h.1.1 tag
  subst x
  exfalso
  apply forbidden F act no hi ne
  rcases act with ⟨_,w⟩ | h
  · exact (w.tag F.B).both tag
  simpa only [insert_comm c b] using Hit.overlap h.1.2 tag

-- A signal between a and y covering a can only be carried temporarily
-- on a double of the third color. The cut forbids both modes.
private def NoHit (p : State α) (a b c : α) :=
  ∀ y i, p.w y = 1 → y ≠ a → Hit p i a y →
    (p.w i = 3 ∨ (p.w i = 2 ∧ Tag p i b ∧ y = c)) → False

private theorem cut_noHit (F : Frame p a b c) (act : Active p a b c d)
    (rules : Rules p a) (foreign : Foreign p a d) : NoHit p a b c := by
  intro y i yr ya hit mode
  rcases mode with hi | ⟨hi,tag,he⟩
  · apply rules.heavy y i yr ya hi
    · exact fun j hj => Hit.roots hit F.A hj
    intro j hj tg
    rcases tg with tg | tg
    · exact Hit.overlap hit tg
    by_cases ne : j ≠ d
    · exact (ya (foreign j y hj ne tg)).elim
    have ej : j=d := by tauto
    subst j
    rcases act with ⟨_,w⟩ | ⟨_, hh | ⟨_,hd⟩⟩
    · by_cases yy : y=b
      · subst y
        exact Hit.wide hit w F.A
      exact (rules.few d b y hj F.ab.symm ya (Ne.symm yy) (w.tag F.B) tg).elim
    · omega
    exact Hit.overlap hit hd
  subst y
  exact rules.carrier c b i yr ya F.ab.symm F.bc hi tag (fun _ _ _ tg => Hit.overlap hit tg)

private theorem pull_noHit (F : Frame p a b c) (act : Active p a b c d)
    (tr : Turn p g q) (ok : Gain p g q) (fix : p.roots = q.roots)
    (foreign : Foreign p a d) (no : NoHit q a b c) : NoHit p a b c := by
  intro y i yr ya hit mode
  have yq : q.w y = 1 := ((F.advance fix).root y).2 ((F.root y).1 yr)
  rcases mode with heavy | ⟨double, tag, yc⟩
  · have out : ¬ (g.lo = i ∧ p.w g.hi = 1) := by
      rintro ⟨he,hr⟩
      have := Turn.threeDead tr ok (he.symm ▸ heavy)
      have hs := tr.sum
      rw [he,heavy,hr] at hs
      rw [he] at this
      omega
    have hit' := Hit.step hit tr fix (fun l r => (out ⟨l,r⟩).elim)
    apply no y (move p g i) yq ya hit'
    by_cases lo : i = g.lo
    · subst i
      have nr : p.w g.hi ≠ 1 := fun hr => out ⟨rfl,hr⟩
      simp only [move, eq_self, true_and, if_pos nr, tr.hi]
      by_cases same : p.w g.hi = 3
      · exact .inl same
      have sm : p.w g.hi = 2 := by have := p.pos g.hi; have := tr.order; omega
      have dead := Turn.threeDead tr ok heavy
      have nt : ¬Tag p g.hi a := fun tg =>
        Turn.deadNoTogether tr dead (Hit.overlap hit tg) (by simp) (by simp)
      obtain ⟨x,tg⟩ := tag_exists p sm
      have high : g.hi = d := by
        by_contra hn
        exact nt ((foreign _ _ sm hn tg) ▸ tg)
      subst d
      rcases act with ⟨_,wd⟩ | ⟨_, hd | ⟨_,ta⟩⟩
      · have nb : y ≠ b := by
          intro h
          subst y
          exact Turn.deadNoTogether tr dead (Hit.wide hit wd F.A) (by simp) (by simp)
        have yc : y = c := (((F.root y).1 yr).resolve_left ya).resolve_left nb
        have tgb := tr.tag (F.advance fix).B (wd.tag F.B)
        exact .inr ⟨sm, by simpa [g.ne.symm] using tgb, yc⟩
      · omega
      exact (nt ta).elim
    exact .inl (by simp [move, lo, tr.other lo, heavy])
  subst y
  have exit (lo : g.lo=i) (hr : p.w g.hi=1) : g.hi=a ∨ g.hi=c := by
    have hn := Tag.noExit tag double tr ok lo
    have := (F.root _).1 hr
    tauto
  apply no c (move p g i) yq ya (Hit.step hit tr fix exit)
  by_cases out : g.lo=i ∧ p.w g.hi=1
  · obtain ⟨lo,rt⟩ := out
    subst i
    exact .inl (by simpa [move,rt] using Turn.twoExit tr ok double rt)
  exact .inr ⟨Turn.doubleStay tr double out,Tag.step tag tr fix out,rfl⟩

private theorem ban (F : Frame p a b c) (tr : Turn p g q)
    (ok : Gain p g q) (fix : p.roots = q.roots) (no : NoHit q a b c)
    (lo : p.w g.lo = 2) (hi : g.hi=a) : False := by
  obtain ⟨y,tag⟩ := tag_exists p lo
  have ya : y ≠ a := by
    intro h
    exact Tag.noExit tag lo tr ok rfl (hi.trans h.symm)
  have yq := ((F.advance fix).root y).2 ((F.root y).1 (tag_root tag))
  exact no y g.lo yq ya (Tag.exitHit tag lo tr rfl hi)
    (.inl (Turn.twoExit tr ok lo (hi.symm ▸ F.A)))

private def NoMix (p : State α) (b c d : α) :=
  p.w d = 2 → Tag p d b → Tag p d c → False

private theorem pull_noMix (F : Frame p a b c) (tr : Turn p g q)
    (ok : Gain p g q) (fix : p.roots = q.roots)
    (no : NoMix q b c (move p g d)) (na : p.w g.lo=2 → g.hi ≠ a) :
    NoMix p b c d := by
  intro hd tb tc
  have nd : ¬(g.lo=d ∧ p.w g.hi=1) := by
    rintro ⟨lo,hi⟩
    rcases (F.root _).1 hi with hi | hi | hi
    · exact na (lo.symm ▸ hd) hi
    · exact tb.noExit hd tr ok lo hi
    · exact tc.noExit hd tr ok lo hi
  exact no (tr.doubleStay hd nd) (tb.step tr fix nd) (tc.step tr fix nd)

-- Any double-double collision on the carrier either has an A witness
-- or is constrained by the forbidden mixed tags on the next carrier.
private theorem pair_mode (F : Frame p a b c) (act : Active p a b c d)
    (tr : Turn p g q) (fix : p.roots = q.roots)
    (no : NoMix q b c (move p g d)) (lo : p.w g.lo = 2) (hi : p.w g.hi = 2)
    (touch : d=g.lo ∨ d=g.hi) :
    Tag p d a ∨ Wide p d b ∧
      (∀ i x, (i=g.lo ∨ i=g.hi) → Tag p i x → x=a ∨ x=b) := by
  have hw : p.w d=2 := by rcases touch with e | e <;> simp [e,lo,hi]
  rcases act with ⟨_,w⟩ | ⟨_,hh | ⟨_,tag⟩⟩
  · refine .inr ⟨w,?_⟩
    intro i x hit tag
    rcases (F.root _).1 (tag_root tag) with e|e|e
    · exact .inl e
    · exact .inr e
    subst x
    have nd (j : α) : ¬(g.lo=j ∧ p.w g.hi=1) := by simp [hi]
    have moves {j : α} (e : j=g.lo ∨ j=g.hi) : move p g j = g.hi := by
      rcases e with e | e <;> simp [move,e,hi,g.ne.symm]
    have tg := tag.step tr fix (nd i)
    rw [moves hit, ← moves touch] at tg
    exact (no (tr.doubleStay hw (nd d)) ((w.tag F.B).step tr fix (nd d)) tg).elim
  · omega
  · exact .inl tag

private theorem frame_of_two (ha : p.w a=1) (hb : p.w b=1) (ab : a ≠ b)
    (num : p.roots.card=3) : ∃ c, Frame p a b c := by
  have am : a ∈ p.roots := by simp [ha]
  have bm : b ∈ p.roots.erase a := by simp [hb, ab.symm]
  have one : ((p.roots.erase a).erase b).card=1 := by
    rw [card_erase_of_mem bm,card_erase_of_mem am,num]
  obtain ⟨c,eq⟩ := card_eq_one.mp one
  have cm : c ∈ (p.roots.erase a).erase b := by simp [eq]
  obtain ⟨cb,cm⟩ := mem_erase.mp cm
  have ca := (mem_erase.mp cm).1
  refine ⟨c,?_,ab,ca.symm,cb.symm⟩
  rw [←eq,insert_erase bm,insert_erase am]

private theorem frame_of_one (ha : p.w a=1) (num : p.roots.card=3) :
    ∃ b c, Frame p a b c := by
  have two : (p.roots.erase a).card=2 := by rw [card_erase_of_mem (by simp [ha]),num]
  obtain ⟨b,hm⟩ := card_pos.mp (show 0 < (p.roots.erase a).card by omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hm
  exact ⟨b,frame_of_two ha (mem_filter.mp hb).2 ba.symm num⟩

private structure Invariant (p : State α) (a b c d : α) : Prop where
  alert : ∀ s, ¬Alert3 p a d s
  hit : NoHit p a b c
  mix : NoMix p b c d

-- Pull the obstruction back one step at a time, while following the
-- carrier forwards. Ban a root tap first, then propagate the quartet,
-- then use it to exclude outsiders and propagate the triple obstruction.
private theorem stable (path : Path true p gs t) (e : p.roots=t.roots)
    (F : Frame p a b c) (num : p.roots.card = 3) (rules : Rules t a)
    (act : Active p a b c d) : Invariant p a b c d := by
  induction path generalizing d with
  | nil p =>
    have al : ∀ s, ¬Alert3 p a d s := fun s h => h.off (rules.protect s h.size h.both)
    exact ⟨al, cut_noHit F act rules (no_foreign F act al),
      fun hd => rules.few d b c hd F.ab.symm F.ac.symm F.bc⟩
  | @cons p g q gs t tr ok tail ih =>
    have gain := ok rfl
    obtain ⟨nr, fix, after⟩ := split_roots tr gain tail e
    have next := ih after (F.advance fix) (by rw [←fix,num]) rules
      (act.advance tr gain fix F tail after rules)
    have na := ban F tr gain fix next.hit
    have al : ∀ s, ¬Alert3 p a d s := by
      intro s h
      apply next.alert s
      apply h.step tr gain nr F.A num na act.small
      intro lo hi touch four
      exact collide3 tr lo hi four (F.advance fix).A F.B
        (pair_mode F act tr fix next.mix lo hi touch) touch
    exact ⟨al, pull_noHit F act tr gain fix (no_foreign F act al) next.hit,
      pull_noMix F tr gain fix next.mix na⟩

end Three

open Three
variable {p t : State α} {gs : List (Gate α)} {a b d : α}

-- At the last merger the new double has all the cross pairs of the
-- merged root. Its width of coverage is the only merger fact needed.
theorem stable_three (P : Path true p gs t) (eq : p.roots=t.roots) (num : p.roots.card=3)
    (rules : Rules t a) (hd : p.w d=2) (hb : p.w b=1) (wd : Wide p d b) :
    Four.After p a b d := by
  have ha : p.w a=1 := by
    have hm : a ∈ t.roots := by simp [rules.root]
    exact (mem_filter.mp (P.rootsSub hm)).2
  obtain ⟨x,y,H⟩ := frame_of_one ha num
  have ba : b≠a := by
    intro he
    subst b
    exact narrow P eq H rules hd wd
  obtain ⟨c,F⟩ := frame_of_two ha hb ba.symm num
  have act : Active p a b c d := .inl ⟨hd,wd⟩
  have facts := stable P eq F num rules act
  refine ⟨num,ha,ba,no_foreign F act facts.alert,?_,?_,?_⟩
  · exact fun i hi _ w => narrow P eq F rules hi w
  · intro i h hp
    exact facts.hit i h hp.root hp.diff hp.cover (.inl hp.heavy)
  intro s hs hit on small
  by_contra off
  apply facts.alert s
  refine ⟨hs,off,on,hit,?_⟩
  intro i hi hw
  have := small i hi
  omega

end TopK
