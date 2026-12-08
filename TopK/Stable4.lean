import TopK.Witness
import TopK.History

namespace TopK

variable {α : Type} [DecidableEq α] [Fintype α]
variable {a b d h : α} {p q : State α} {g : Gate α}

namespace Four

/-- Triple witnesses reaching h cover all singleton inputs assigned to a. -/
structure Poison (p : State α) (a b h : α) : Prop where
  root : p.w b = 1
  diff : b ≠ a
  heavy : p.w h = 3
  cover : ∀ x, At p a x → ∃ s : Finset α,
    s.card ≤ 3 ∧ x ∈ s ∧ (∃ y ∈ s, At p b y) ∧ h ∈ p.val s

/-- Properties needed at the first instant with three roots, just after a
    singleton merger into root x creating double l. -/
structure After (p : State α) (a x l : α) : Prop where
  count : p.roots.card = 3
  root : p.w a = 1
  diff : x ≠ a
  only : ∀ d y, p.w d = 2 → d ≠ l → Tag p d y → y = a
  narrow : ∀ d, p.w d = 2 → d ≠ l → ¬ Wide p d a
  noPoison : ∀ b h, ¬ Poison p a b h
  protect : ∀ s : Finset α, s.card = 4 → l ∈ p.val s → p.roots.erase a ⊆ p.val s →
    (∀ i ∈ p.val s, p.w i ≤ 3) → a ∈ p.val s

/-- All other roots are occupied on this four-point test, and no weight-four bit is lit. -/
structure Alert (p : State α) (a : α) (s : Finset α) : Prop where
  size : s.card = 4
  off : a ∉ p.val s
  on : p.roots.erase a ⊆ p.val s
  small : ∀ i ∈ p.val s, p.w i ≤ 3

structure Safe (p : State α) (a : α) : Prop where
  count : p.roots.card = 4
  root : p.w a = 1
  noAlert : ∀ s, ¬ Alert p a s
  only : ∀ d x, p.w d = 2 → Tag p d x → x = a
  noPoison : ∀ b h, ¬ Poison p a b h
  narrow : ∀ d, p.w d = 2 → ¬ Wide p d a

theorem rootEq (fix : p.roots = q.roots) (x : α) : p.w x = 1 ↔ q.w x = 1 := by
  have : x ∈ p.roots ↔ x ∈ q.roots := by rw [fix]
  simpa only [State.roots, Finset.mem_filter, Finset.mem_univ, true_and] using this

theorem outlet (tr : Turn p g q) (gain : Gain p g q) (rt : p.w g.hi = 1)
    (sm : p.w g.lo ≤ 3) (nr : p.w g.lo ≠ 1) : p.w g.lo = 2 ∧ q.w g.lo = 3 := by
  have hp := p.pos g.lo
  have hs := tr.sum
  unfold Gain level at gain
  split_ifs at gain <;> omega

theorem alertStep (tr : Turn p g q) (gain : Gain p g q)
    (nr : p.w g.lo ≠ 1) (r : p.w a = 1) (count : p.roots.card = 4)
    (ban : p.w g.lo = 2 → g.hi ≠ a) {s : Finset α} (al : Alert p a s) :
    Alert q a s := by
  have fix := tr.sameRoots nr
  have unique : ((p.val s) \ (p.roots.erase a)).card = 1 := by
    have ha : a ∈ p.roots := by simp [r]
    rw [Finset.card_sdiff_of_subset al.on, p.card, al.size,
        Finset.card_erase_of_mem ha, count]
  have small : ∀ i ∈ q.val s, q.w i ≤ 3 := by
    intro i hi
    by_cases lo : i = g.lo
    · subst i
      rw [tr.val, mem_step_lo] at hi
      have rt : p.w g.hi = 1 := by
        by_contra hn
        have l : g.lo ∈ (p.val s) \ (p.roots.erase a) := by simp [nr, hi.1]
        have h : g.hi ∈ (p.val s) \ (p.roots.erase a) := by simp [hn, hi.2]
        obtain ⟨v,hv⟩ := Finset.card_eq_one.mp unique
        rw [hv, Finset.mem_singleton] at l h
        exact g.ne (l.trans h.symm)
      exact (outlet tr gain rt (al.small _ hi.1) nr).2.le
    · rw [tr.other lo]
      by_cases he : i = g.hi
      · subst i
        rw [tr.val, mem_step_hi] at hi
        rcases hi with hl | hh
        · exact tr.order.trans (al.small _ hl)
        · exact al.small _ hh
      · rw [tr.val, mem_step_other _ _ lo he] at hi
        exact al.small _ hi
  refine ⟨al.size, ?_, ?_, small⟩
  · intro lit
    have ne : a ≠ g.lo := by rintro rfl; exact nr r
    by_cases he : a = g.hi
    · subst a
      rw [tr.val, mem_step_hi] at lit
      rcases lit with ll | lh
      · exact ban (outlet tr gain r (al.small _ ll) nr).1 rfl
      · exact al.off lh
    · rw [tr.val, mem_step_other _ _ ne he] at lit
      exact al.off lit
  · rw [← fix]
    intro i hi
    have rt : p.w i = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    exact tr.lit ((rootEq fix _).1 rt) (al.on hi)

theorem Poison.roots (z : Poison p a b h) {x y i : α}
    (ax : At p a x) (iy : At p i y) : Together p {a,b,h,i} := by
  obtain ⟨s,hs,hx,⟨v,hv,bv⟩,hh⟩ := z.cover x ax
  have sub := p.mono (Finset.subset_insert y s)
  refine ⟨insert y s, ?_, ?_⟩
  · have hc := Finset.card_insert_le y s
    omega
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨sub (At.lit ax hx), sub (At.lit bv hv), sub hh,
            At.lit iy (Finset.mem_insert_self _ _)⟩

theorem Poison.doubles (z : Poison p a b h) (t : Tag p d a) :
    Together p {a,b,h,d} := by
  obtain ⟨r,hr,hd,root⟩ := t
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < r.card by omega)
  obtain ⟨s,hs,hx',⟨v,hv,bv⟩,hh⟩ := z.cover x (root x hx)
  refine ⟨s ∪ r, ?_, ?_⟩
  · have hi := Finset.card_union_add_card_inter s r
    have pos : 0 < (s ∩ r).card := Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hx',hx⟩⟩
    omega
  · have lm : p.val s ⊆ p.val (s ∪ r) := p.mono Finset.subset_union_left
    have rm : p.val r ⊆ p.val (s ∪ r) := p.mono Finset.subset_union_right
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨rm (At.lit (root x hx) hx), lm (At.lit bv hv), lm hh, rm hd⟩

theorem noOutlet (tr : Turn p g q) (gain : Gain p g q)
    (d : p.w g.lo = 2) (tag : Tag p g.lo g.hi) : False := by
  obtain ⟨s,pair⟩ := tag
  have hs := pair.1
  have hq : g.lo ∈ q.val s := by
    rw [tr.val, mem_step_lo]
    exact ⟨pair.2.1,pair.lit⟩
  have hv := q.below hq
  unfold Gain level at gain
  split_ifs at gain <;> omega

theorem upDouble (tr : Turn p g q) (wt : p.w d = 2)
    (keep : d = g.lo → p.w g.hi ≠ 1) : q.w (if d = g.lo then g.hi else d) = 2 := by
  split
  · rename_i hl
    rw [tr.hi]
    have ho := tr.order
    have hp := p.pos g.hi
    have hn := keep hl
    rw [hl] at wt
    omega
  · rename_i hl
    rw [tr.other hl, wt]

theorem safeOfRules (rules : Rules p a) (count : p.roots.card = 4) : Safe p a := by
  refine ⟨count, rules.root, ?_, rules.only count, ?_, rules.narrow⟩
  · intro s al
    apply al.off
    apply rules.protect s al.size
    intro i hi wt
    have := al.small i hi
    omega
  · intro b h z
    apply rules.heavy b h z.root z.diff z.heavy
    · intro i hi
      obtain ⟨x,hx⟩ := root_at rules.root
      obtain ⟨y,hy⟩ := root_at hi
      exact z.roots hx hy
    · intro d hd _
      obtain ⟨v,hv⟩ := tag_exists p hd
      have eq := rules.only count d v hd hv
      exact z.doubles (eq ▸ hv)

theorem tagAlert (hr : p.w a = 1) (count : p.roots.card = 4) (wt : p.w d = 2)
    (tg : Tag p d b) (diff : b ≠ a) : ∃ s, Alert p a s := by
  let R := p.roots.erase a
  have rb : p.w b = 1 := tag_root tg
  have ha : a ∈ p.roots := by simp [hr]
  have hb : b ∈ R := by simp [R,rb,diff]
  have hd : d ∉ R := by simp [R,wt]
  have num : R.card = 3 := by simp [R,Finset.card_erase_of_mem ha,count]
  have two : (R.erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, num]
  obtain ⟨i,j,_,eq⟩ := Finset.card_eq_two.mp two
  have all : R = {b,i,j} := by rw [← eq, Finset.insert_erase hb]
  have root : ∀ v ∈ R, p.w v = 1 := by
    intro v hv
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
  obtain ⟨s,size,hs⟩ := tg.roots (root i (by simp [all])) (root j (by simp [all]))
  have sub : insert d R ⊆ p.val s := by
    rw [all]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs ⊢
    exact ⟨hs.2.2.2, hs.1, hs.2.1, hs.2.2.1⟩
  have four : (insert d R).card = 4 := by rw [Finset.card_insert_of_notMem hd,num]
  have e : insert d R = p.val s := Finset.eq_of_subset_of_card_le sub (by rw [four,p.card];exact size)
  have ac : a ≠ d := by rintro rfl; omega
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · rw [← p.card s, ← e, four]
  · rw [← e]; simp [R,ac]
  · rw [← e]; exact Finset.subset_insert _ _
  · intro v hv
    rw [← e,Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · omega
    · have := root v hv
      omega

theorem exitLit (tr : Turn p g q) {s : Finset α}
    (hl : g.lo ∈ p.val s) (hh : g.hi ∈ p.val s) : g.lo ∈ q.val s := by
  rw [tr.val, mem_step_lo]
  exact ⟨hl,hh⟩

theorem fromExit (tr : Turn p g q) (stable : p.roots = q.roots)
    (wt : q.w g.lo = 3) (tg : Tag p g.lo b) (neq : b ≠ g.hi) :
    Poison q g.hi b g.lo := by
  have rb := (rootEq stable b).1 (tag_root tg)
  refine ⟨rb,neq,wt,?_⟩
  intro x hx
  obtain ⟨s,hs,hl,root⟩ := tg
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  refine ⟨insert x s, ?_, Finset.mem_insert_self _ _,
    ⟨y,Finset.mem_insert_of_mem hy, tr.at rb (root y hy)⟩, ?_⟩
  · have := Finset.card_insert_le x s
    omega
  · exact exitLit tr (p.mono (Finset.subset_insert _ _) hl)
      (((tr.at_iff stable).1 hx).lit (Finset.mem_insert_self _ _))

theorem fromWideExit (tr : Turn p g q) (stable : p.roots = q.roots)
    (wt : q.w g.lo = 3) (wd : Wide p g.lo a) (rb : p.w g.hi = 1) (neq : g.hi ≠ a) :
    Poison q a g.hi g.lo := by
  have r := tr.hi.trans rb
  obtain ⟨y,hy⟩ := root_at rb
  refine ⟨r,neq,wt,?_⟩
  intro x hx
  obtain ⟨s,hs,sx⟩ := wd x ((tr.at_iff stable).1 hx)
  refine ⟨insert y s, ?_, Finset.mem_insert_of_mem sx,
    ⟨y,Finset.mem_insert_self _ _,tr.at r hy⟩, ?_⟩
  · have := Finset.card_insert_le y s
    have := hs.1
    omega
  · exact exitLit tr (p.mono (Finset.subset_insert _ _) hs.2.1)
      (hy.lit (Finset.mem_insert_self _ _))

theorem onlyStep (tr : Turn p g q) (gain : Gain p g q) (nr : p.w g.lo ≠ 1)
    (safe : Safe q a) (hd : p.w d = 2) (tg : Tag p d b) : b = a := by
  have stable := tr.sameRoots nr
  have pr := (rootEq stable a).2 safe.root
  have n : p.roots.card = 4 := by rw [stable,safe.count]
  by_contra ne
  by_cases e : d = g.lo ∧ p.w g.hi = 1
  · obtain ⟨rfl,rt⟩ := e
    have wt : q.w g.lo = 3 := (outlet tr gain rt (by omega) nr).2
    by_cases same : g.hi = a
    · subst a
      exact safe.noPoison _ _ (fromExit tr stable wt tg ne)
    · obtain ⟨s,al⟩ := tagAlert pr n hd tg ne
      exact safe.noAlert s (alertStep tr gain nr pr n (fun _ => same) al)
  · have wt := upDouble tr hd (fun hl hr => e ⟨hl,hr⟩)
    have tq := tr.tag ((rootEq stable _).1 (tag_root tg)) tg
    exact ne (safe.only _ _ wt tq)

theorem poisonStep (tr : Turn p g q) (gain : Gain p g q) (nr : p.w g.lo ≠ 1)
    (only : ∀ d x, p.w d = 2 → Tag p d x → x = a) (z : Poison p a b h) :
    Poison q a b (if h = g.lo then g.hi else h) := by
  have stable := tr.sameRoots nr
  have rb := (rootEq stable b).1 z.root
  refine ⟨rb,z.diff,?_,?_⟩
  · by_cases hl : h = g.lo
    · subst h
      rw [if_pos rfl,tr.hi]
      have hw := z.heavy
      have ho := tr.order
      have hp := p.pos g.hi
      have ht : q.w g.lo = 5 := by
        have hb := q.bound g.lo
        unfold Gain level at gain
        split_ifs at gain <;> omega
      have su := tr.sum
      by_contra hn
      have dbl : p.w g.hi = 2 := by omega
      obtain ⟨v,hv⟩ := tag_exists p dbl
      have eq := only _ _ dbl hv
      obtain ⟨s,sz,hs⟩ := z.doubles (eq ▸ hv)
      have lt := q.below (exitLit tr (hs (by simp)) (hs (by simp)))
      omega
    · rw [if_neg hl,tr.other hl,z.heavy]
  · intro x hx
    obtain ⟨s,sz,sx,⟨y,sy,by'⟩,lit⟩ := z.cover x ((tr.at_iff stable).1 hx)
    exact ⟨s,sz,sx,⟨y,sy,tr.at rb by'⟩,tr.orLit lit⟩

theorem safeStep (tr : Turn p g q) (gain : Gain p g q) (safe : Safe q a) : Safe p a := by
  by_cases nr : p.w g.lo = 1
  · obtain ⟨hi,lo,_⟩ := tr.merge gain nr
    have wd := tr.wide nr
    have eq := safe.only _ _ lo (wd.tag (tr.hi.trans hi))
    exact (safe.narrow _ lo (eq ▸ wd)).elim
  have stable := tr.sameRoots nr
  have pr := (rootEq stable a).2 safe.root
  have n : p.roots.card = 4 := by rw [stable,safe.count]
  have only : ∀ d x, p.w d = 2 → Tag p d x → x = a :=
    fun _ _ hd tg => onlyStep tr gain nr safe hd tg
  have ban : p.w g.lo = 2 → g.hi ≠ a := by
    intro wt eq
    obtain ⟨v,tg⟩ := tag_exists p wt
    have hv := (only _ _ wt tg).trans eq.symm
    exact noOutlet tr gain wt (hv ▸ tg)
  refine ⟨n,pr,?_,only,?_,?_⟩
  · intro s al
    exact safe.noAlert s (alertStep tr gain nr pr n ban al)
  · intro b h z
    exact safe.noPoison _ _ (poisonStep tr gain nr only z)
  · intro d hd wd
    by_cases e : d = g.lo ∧ p.w g.hi = 1
    · obtain ⟨rfl,hi⟩ := e
      have wt : q.w g.lo = 3 := (outlet tr gain hi (by omega) nr).2
      exact safe.noPoison _ _ (fromWideExit tr stable wt wd hi (ban hd))
    · have wt := upDouble tr hd (fun hl hr => e ⟨hl,hr⟩)
      exact safe.narrow _ wt (tr.wide_step stable wd)

theorem safePath {gs : List (Gate α)} (chain : Path true p gs q) (safe : Safe q a) :
    Safe p a := by
  induction chain with
  | nil => exact safe
  | cons tr ok _ ih => exact safeStep tr (ok rfl) (ih safe)

theorem noStart (init : ∀ i, p.w i = 1) (many : 6 ≤ Fintype.card α) (safe : Safe p a) :
    False := by
  have e : p.roots = Finset.univ := by ext i; simp [init]
  have n := safe.count
  rw [e,Finset.card_univ] at n
  omega

/-- Pull the three-root invariants back across the last merger. -/
theorem beforeMerge (tr : Turn p g q) (ok : Gain p g q)
    (lo : p.w g.lo = 1) (s : After q a g.hi g.lo) : Safe p a := by
  obtain ⟨hi,db,roots⟩ := tr.merge ok lo
  have na := tr.notLo s.root
  have nh := s.diff.symm
  have ar : p.w a = 1 := (tr.other na).symm.trans s.root
  have same {i : α} : At q a i ↔ At p a i := by
    unfold At
    rw [tr.val, mem_step_other _ _ na nh]
  let out := fun x : α => if x = g.lo then g.hi else x
  have root {x : α} (hx : p.w x = 1) : q.w (out x) = 1 := by
    by_cases hl : x = g.lo
    · simp only [out,if_pos hl,tr.hi,hi]
    · simp only [out,if_neg hl,tr.other hl,hx]
  have diff {x : α} (hx : x ≠ a) : out x ≠ a := by
    by_cases hl : x = g.lo
    · simpa only [out,if_pos hl] using s.diff
    · simpa only [out,if_neg hl] using hx
  have fresh : g.lo ∉ q.roots := by simp [db]
  have count : p.roots.card = 4 := by
    rw [roots,Finset.card_insert_of_notMem fresh,s.count]
  refine ⟨count,ar,?_,?_,?_,?_⟩
  · intro u al
    have ll : g.lo ∈ p.val u := al.on (by simp [lo,na.symm])
    have hh : g.hi ∈ p.val u := al.on (by simp [hi,s.diff])
    have eq : q.val u = p.val u := by rw [tr.val]; simp [step,hh]
    apply al.off
    rw [← eq]
    apply s.protect u al.size (by rw [eq]; exact ll)
    · rw [eq]
      intro i hi
      apply al.on
      obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hi
      rw [roots]
      exact Finset.mem_erase.mpr ⟨hn,Finset.mem_insert_of_mem hr⟩
    · intro i hl
      by_cases e : i = g.lo
      · subst i
        omega
      · rw [tr.other e]
        rw [eq] at hl
        exact al.small i hl
  · intro d x wt tg
    have ne : d ≠ g.lo := by rintro rfl; omega
    have wt' := (tr.other ne).trans wt
    by_contra hn
    obtain ⟨u,sz,lit,hm⟩ := tg
    apply diff hn
    apply s.only d (out x) wt' ne
    exact ⟨u,sz,tr.litOfNe ne lit,fun i e => tr.orLit (hm i e)⟩
  · intro b h z
    have ne : h ≠ g.lo := by rintro rfl; have := z.heavy; omega
    apply s.noPoison (out b) h
    refine ⟨root z.root,diff z.diff,(tr.other ne).trans z.heavy,?_⟩
    intro x hx
    obtain ⟨u,sz,hm,⟨y,hy,by'⟩,lh⟩ := z.cover x (same.1 hx)
    exact ⟨u,sz,hm,⟨y,hy,tr.orLit by'⟩,tr.litOfNe ne lh⟩
  · intro d wt wd
    have ne : d ≠ g.lo := by rintro rfl; omega
    apply s.narrow d ((tr.other ne).trans wt) ne
    intro x hx
    obtain ⟨u,hu,hx'⟩ := wd x (same.1 hx)
    exact ⟨u,by simpa only [if_neg ne] using tr.pair s.root hu,hx'⟩

end Four
theorem impossible4 {gs : List (Gate α)} (chain : Path true p gs q)
    (init : ∀ i, p.w i = 1) (many : 6 ≤ Fintype.card α)
    (count : q.roots.card = 4) (rules : Rules q a) : False :=
  Four.noStart init many (Four.safePath chain (Four.safeOfRules rules count))

theorem impossible3pre {start : State α} {gs : List (Gate α)} (chain : Path true start gs p)
    (init : ∀ i, start.w i = 1) (many : 6 ≤ Fintype.card α)
    (tr : Turn p g q) (ok : Gain p g q) (lo : p.w g.lo = 1)
    (rule : Four.After q a g.hi g.lo) : False :=
  Four.noStart init many (Four.safePath chain (Four.beforeMerge tr ok lo rule))

end TopK
