import TopK.Board
import TopK.Labels
import TopK.Witness
import TopK.Rows

namespace TopK

variable {α : Type} [DecidableEq α] [Fintype α] {p : State α} {a b c u v w h : α}

private theorem boardND (d : Board p a b c u v w) : [a,b,c,u,v,w].Nodup := by
  rcases d with ⟨aa,bb,cc,uu,vv,ww,⟨ab,ac,bc⟩,⟨uv,uw,vw⟩⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  grind

private theorem boardNames (d : Board p a b c u v w) (cut : Cut p) :
    p.lights = {a,b,c,u,v,w} :=
  labelSix p cut.six (boardND d) (by simp [d.a1]) (by simp [d.b1]) (by simp [d.c1])
    d.u2.le d.v2.le d.w2.le

private theorem boardExtra (d : Board p a b c u v w) (cut : Cut p)
    (nr : p.roots.card = 3) (hh : p.w h = 3) :
    [a,b,c,u,v,w,h].Nodup ∧ CanPack p 5 (insert h {a,b,c,u,v,w}) ∅ := by
  refine ⟨?_, ?_⟩
  · rcases d with ⟨aa,bb,cc,uu,vv,ww,⟨ab,ac,bc⟩,⟨uv,uw,vw⟩⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind (splits := 20)
  · simpa [nr, boardNames d cut] using cut.extra h hh

private theorem exchangeTail (e : Together p {a,b,c,h}) : Together p {a,b,h,c} :=
  e.sub (by simp [Finset.insert_subset_iff])

private theorem sharedTag (x : Tag p u a) (y : Tag p v a) : Together p {a,u,v} :=
  (x.both y).sub (by simp)

/-- Test the three partitions of three tags on the six light wires.
The last three finite cases use an extra wire of weight three. -/
theorem constraints (cut : Cut p) (nr : p.roots.card = 3) : Constraints p := by
  constructor
  · intro a b c u v w d tu tv tw
    have nd := boardND d
    have names := boardNames d cut
    have pack : CanPack p 4 {a,b,c,u,v,w} ∅ := by simpa [nr,names] using cut.pack
    have U := tu.roots d.b1 d.c1
    have V := tv.roots d.b1 d.c1
    have W := tw.roots d.b1 d.c1
    have UV := sharedTag tu tv
    have UW := sharedTag tu tw
    have VW := sharedTag tv tw
    refine ⟨?_, ?_, ?_⟩
    · intro r hr hm
      by_contra ha
      have sv := cut.save a d.a1 r hr ha hm
      rw [nr, names] at sv
      exact rows0 p a b c u v w nd sv U V W UV UW VW
    · intro wd
      exact rows3 p a b c u v w nd pack U V W UV UW VW
        (wd.overlap tv d.b1) (wd.overlap tv d.c1) (wd.overlap tw d.b1) (wd.overlap tw d.c1)
    · intro h hh roots doubles
      obtain ⟨nd7,extra⟩ := boardExtra d cut nr hh
      exact rows6 p a b c u v w h nd7 extra U V W UV UW VW
        (exchangeTail (roots c d.c1))
        (exchangeTail (doubles u d.u2 (Or.inl tu)))
        (exchangeTail (doubles v d.v2 (Or.inl tv)))
        (exchangeTail (doubles w d.w2 (Or.inl tw)))
  · intro a b c u v w d tu tv tw
    have nd := boardND d
    have names := boardNames d cut
    have pack : CanPack p 4 {a,b,c,u,v,w} ∅ := by simpa [nr,names] using cut.pack
    have U := tu.roots d.b1 d.c1
    have V := tv.roots d.b1 d.c1
    have W : Together p {a,b,c,w} :=
      (tw.roots d.a1 d.c1).sub (by simp [Finset.insert_subset_iff])
    have UV := sharedTag tu tv
    have UW := tu.both tw
    have VW := tv.both tw
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hm
      by_contra ha
      have sv := cut.save a d.a1 r hr ha hm
      rw [nr, names] at sv
      exact rows1 p a b c u v w nd sv U V W UV UW VW
    · intro wd
      exact rows4 p a b c u v w nd pack U V W UV UW VW
        (wd.overlap tv d.b1) (wd.overlap tv d.c1)
    · intro h hh roots doubles
      obtain ⟨nd7,extra⟩ := boardExtra d cut nr hh
      exact rows7 p a b c u v w h nd7 extra U V W UV UW VW
        (exchangeTail (roots c d.c1))
        (exchangeTail (doubles u d.u2 (Or.inl tu)))
        (exchangeTail (doubles v d.v2 (Or.inl tv)))
        (exchangeTail (doubles w d.w2 (Or.inr tw)))
    · intro h hh roots doubles
      obtain ⟨nd7,extra⟩ := boardExtra d cut nr hh
      exact rows8 p a b c u v w h nd7 extra U V W UV UW VW
        ((roots b d.b1).sub (by simp [Finset.insert_subset_iff]))
        (exchangeTail (doubles u d.u2 (Or.inl tu)))
        (exchangeTail (doubles v d.v2 (Or.inl tv)))
    · rintro ⟨eu,ev⟩
      exact rows5 p a b c u v w nd pack U V W UV UW VW (exchangeTail eu) (exchangeTail ev)
  · intro a b c u v w d tu tv tw
    have pack : CanPack p 4 {a,b,c,u,v,w} ∅ := by simpa [nr,boardNames d cut] using cut.pack
    exact rows2 p a b c u v w (boardND d) pack (tu.roots d.b1 d.c1)
      ((tv.roots d.a1 d.c1).sub (by simp [Finset.insert_subset_iff]))
      ((tw.roots d.a1 d.b1).sub (by simp [Finset.insert_subset_iff]))
      (tu.both tv) (tu.both tw) (tv.both tw)

#print axioms constraints
end TopK
