import TopK.Labels
import TopK.Witness
import TopK.Rows

namespace TopK
variable {α : Type} [DecidableEq α] [Fintype α]
variable {p : State α}

private theorem rootsMax (cut : Cut p) : p.roots.card ≤ 4 := by
  have six := cut.six
  have total := doubleCount p
  by_contra! gt
  rcases (show p.roots.card = 6 ∨ p.roots.card = 5 by omega) with hr | hr
  · obtain ⟨a,ha,_⟩ := rootNext p [] (by simp [hr])
    obtain ⟨b,hb,nb⟩ := rootNext p [a] (by simp [hr])
    obtain ⟨c,hc,nc⟩ := rootNext p [a,b] (by simp [hr])
    obtain ⟨d,hd,nd⟩ := rootNext p [a,b,c] (by simp [hr])
    obtain ⟨u,hu,nu⟩ := rootNext p [a,b,c,d] (by simp [hr])
    obtain ⟨v,hv,nv⟩ := rootNext p [a,b,c,d,u] (by simp [hr])
    have fresh : [a,b,c,d,u,v].Nodup := by
      simp at nb nc nd nu nv ⊢
      grind
    have keep := labelSix p six fresh (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have pack := cut.pack
    rw [hr, keep] at pack
    apply rows13 p a b c d u v fresh pack <;> apply four_roots <;> assumption
  · obtain ⟨v,h⟩ := Finset.card_pos.mp (show 0 < p.doubles.card by omega)
    have hv := (Finset.mem_filter.mp h).2
    obtain ⟨a,tag⟩ := tag_exists p hv
    have ha := tag_root tag
    obtain ⟨b,hb,nb⟩ := rootNext p [a] (by simp [hr])
    obtain ⟨c,hc,nc⟩ := rootNext p [a,b] (by simp [hr])
    obtain ⟨d,hd,nd⟩ := rootNext p [a,b,c] (by simp [hr])
    obtain ⟨u,hu,nu⟩ := rootNext p [a,b,c,d] (by simp [hr])
    have fresh : [a,b,c,d,u,v].Nodup := by
      simp at nb nc nd nu ⊢
      grind
    have keep := labelSix p six fresh (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have pack := cut.pack
    rw [hr, keep] at pack
    apply rows14 p a b c d u v fresh pack
    all_goals first | apply four_roots <;> assumption | apply tag.roots <;> assumption

private theorem layout (cut : Cut p) (hr : p.roots.card = 4) {a b u v : α}
    (ha : p.w a = 1) (hb : p.w b = 1) (ab : a ≠ b)
    (hu : p.w u = 2) (hv : p.w v = 2) (uv : u ≠ v) :
    ∃ c d, p.w c = 1 ∧ p.w d = 1 ∧ [a,b,c,d,u,v].Nodup ∧
      p.lights = {a,b,c,d,u,v} := by
  obtain ⟨c,hc,nc⟩ := rootNext p [a,b] (by simp [hr])
  obtain ⟨d,hd,nd⟩ := rootNext p [a,b,c] (by simp [hr])
  have fresh : [a,b,c,d,u,v].Nodup := by
    simp at nc nd ⊢
    grind
  exact ⟨c,d,hc,hd,fresh,labelSix p cut.six fresh (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)⟩

private theorem sameTag (cut : Cut p) (hr : p.roots.card = 4) {a b u v : α}
    (hu : p.w u = 2) (hv : p.w v = 2) (uv : u ≠ v)
    (tu : Tag p u a) (tv : Tag p v b) : a = b := by
  by_contra ab
  have ha := tag_root tu
  have hb := tag_root tv
  obtain ⟨c,d,hc,hd,nd,keep⟩ := layout cut hr ha hb ab hu hv uv
  have pack := cut.pack
  rw [hr, keep] at pack
  apply rows9 p a b c d u v nd pack (four_roots ha hb hc hd) (tu.both tv)
    (tu.roots hc hd) (tu.roots hb hd) (tu.roots hb hc) (tv.roots hc hd)
  · exact (tv.roots ha hd).sub (by simp [Finset.insert_subset_iff])
  · exact (tv.roots ha hc).sub (by simp [Finset.insert_subset_iff])

private theorem narrowFour (cut : Cut p) (hr : p.roots.card = 4) {a u v : α}
    (hu : p.w u = 2) (hv : p.w v = 2) (uv : u ≠ v)
    (tu : Tag p u a) (tv : Tag p v a) (w : Wide p u a) : False := by
  have ha := tag_root tu
  obtain ⟨b,hb,nb⟩ := rootNext p [a] (by simp [hr])
  have ab : a ≠ b := Ne.symm (by simpa using nb)
  obtain ⟨c,d,hc,hd,nd,keep⟩ := layout cut hr ha hb ab hu hv uv
  have pack := cut.pack
  rw [hr, keep] at pack
  exact rows11 p a b c d u v nd pack (four_roots ha hb hc hd)
    (by simpa using tu.both tv) (tu.roots hc hd) (tu.roots hb hd) (tu.roots hb hc)
    (tv.roots hc hd) (tv.roots hb hd) (tv.roots hb hc)
    (w.overlap tv hb) (w.overlap tv hc) (w.overlap tv hd)

/-- Finite packing constraints force one shared, protected root at the four-root cut. -/
theorem cutFour (cut : Cut p) (many : 4 ≤ p.roots.card) :
    p.roots.card = 4 ∧ ∃ a, Rules p a := by
  have hr := Nat.le_antisymm (rootsMax cut) many
  have count := doubleCount p
  obtain ⟨u,v,uv,e⟩ := Finset.card_eq_two.mp (show p.doubles.card = 2 by
    have := cut.six
    omega)
  have hu : p.w u = 2 := (Finset.mem_filter.mp (show u ∈ p.doubles by simp [e])).2
  have hv : p.w v = 2 := (Finset.mem_filter.mp (show v ∈ p.doubles by simp [e])).2
  obtain ⟨a,tu⟩ := tag_exists p hu
  obtain ⟨x,tv⟩ := tag_exists p hv
  have eq := sameTag cut hr hu hv uv tu tv
  subst x
  have ha := tag_root tu
  have onlyTag : ∀ d x, p.w d = 2 → Tag p d x → x = a := by
    intro d x hd tx
    by_cases du : d = u
    · subst d
      exact sameTag cut hr hu hv uv tx tv
    · exact sameTag cut hr hd hu du tx tu
  refine ⟨hr, a, ha, ?_, ?_, ?_, fun _ => onlyTag, ?_, ?_⟩
  · intro r size agree
    by_contra missing
    obtain ⟨b,hb,nb⟩ := rootNext p [a] (by simp [hr])
    have ab : a ≠ b := Ne.symm (by simpa using nb)
    obtain ⟨c,d,hc,hd,nd,keep⟩ := layout cut hr ha hb ab hu hv uv
    have pack := cut.save a ha r size missing agree
    rw [hr, keep] at pack
    exact rows10 p a b c d u v nd pack (four_roots ha hb hc hd)
      (by simpa using tu.both tv) (tu.roots hc hd) (tu.roots hb hd) (tu.roots hb hc)
      (tv.roots hc hd) (tv.roots hb hd) (tv.roots hb hc)
  · intro d hd w
    by_cases du : d = u
    · subst d
      exact narrowFour cut hr hu hv uv tu tv w
    · exact narrowFour cut hr hd hu du (w.tag ha) tu w
  · intro d x y hd nx _ _ tx _
    exact nx (onlyTag d x hd tx)
  · intro b h hb ba hh roots doubles
    obtain ⟨c,d,hc,hd,nd,keep⟩ := layout cut hr ha hb ba.symm hu hv uv
    have fresh : [a,b,c,d,u,v,h].Nodup := by
      simp at nd ⊢
      grind
    have pack := cut.extra h hh
    rw [hr, keep] at pack
    apply rows12 p a b c d u v h fresh pack (four_roots ha hb hc hd)
      (by simpa using tu.both tv) (tu.roots hc hd) (tu.roots hb hd) (tu.roots hb hc)
      (tv.roots hc hd) (tv.roots hb hd) (tv.roots hb hc)
    · exact (roots c hc).sub (by simp [Finset.insert_subset_iff])
    · exact (roots d hd).sub (by simp [Finset.insert_subset_iff])
    · exact (doubles u hu (.inl tu)).sub (by simp [Finset.insert_subset_iff])
    · exact (doubles v hv (.inl tv)).sub (by simp [Finset.insert_subset_iff])
  · intro b c h _ _ ca _ hh tc _
    exact ca (onlyTag h c hh tc)

end TopK
