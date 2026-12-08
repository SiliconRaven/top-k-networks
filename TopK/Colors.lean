import TopK.Board
import TopK.Labels
import TopK.Witness

namespace TopK
namespace Colors
variable {α : Type} [DecidableEq α] [Fintype α] {p : State α}
variable {a b c u v w d h : α}

structure Three (p : State α) : Prop extends Constraints p where
  roots : p.roots.card = 3
  doubles : p.doubles.card = 3

structure Twins (p : State α) (a u v : α) : Prop where
  u2 : p.w u = 2
  v2 : p.w v = 2
  ne : u ≠ v
  ua : Tag p u a
  va : Tag p v a

theorem Twins.sym (k : Twins p a u v) : Twins p a v u :=
  ⟨k.v2,k.u2,k.ne.symm,k.va,k.ua⟩

theorem Three.twins (e : Three p) : ∃ a u v, Twins p a u v := by
  obtain ⟨u,v,w,uv,uw,vw,E⟩ := Finset.card_eq_three.mp e.doubles
  have get (i) (hi : i ∈ ({u,v,w} : Finset α)) : p.w i = 2 := by
    rw [← E] at hi
    exact (Finset.mem_filter.mp hi).2
  have U := get u (by simp)
  have V := get v (by simp)
  have W := get w (by simp)
  obtain ⟨a,ua⟩ := tag_exists p U
  obtain ⟨b,vb⟩ := tag_exists p V
  obtain ⟨c,wc⟩ := tag_exists p W
  by_cases ab : a = b
  · subst b; exact ⟨a,u,v,U,V,uv,ua,vb⟩
  by_cases ac : a = c
  · subst c; exact ⟨a,u,w,U,W,uw,ua,wc⟩
  by_cases bc : b = c
  · subst c; exact ⟨b,v,w,V,W,vw,vb,wc⟩
  exact (e.diverse ⟨tag_root ua,tag_root vb,tag_root wc,U,V,W,
    ⟨ab,ac,bc⟩,⟨uv,uw,vw⟩⟩ ua vb wc).elim

theorem Three.next (e : Three p) (u v : α) :
    ∃ w, p.w w = 2 ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨w, dst, rest⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (List.toFinset_card_le [u,v])
      (show [u,v].length < p.doubles.card by simp [e.doubles]))
  exact ⟨w,(Finset.mem_filter.mp dst).2,by simpa [eq_comm] using rest⟩

theorem Three.rootCases (e : Three p) (A : p.w a = 1) (B : p.w b = 1)
    (C : p.w c = 1) (nd : Triple a b c) {x} (X : p.w x = 1) :
    x = a ∨ x = b ∨ x = c := by
  have h : {a,b,c} = p.roots := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, A, B, C]
    · simp [e.roots, nd.1, nd.2.1, nd.2.2]
  have hx : x ∈ p.roots := by simp [X]
  simpa [← h] using hx

theorem Three.basic (e : Three p) (k : Twins p a u v) (B : p.w b = 1)
    (ba : b ≠ a) : Protected p a ∧ ¬Wide p u a ∧ HeavyBan p a b := by
  obtain ⟨w,W,uw,vw⟩ := e.next u v
  obtain ⟨c,C,cn⟩ := rootNext p [a,b] (by simp [e.roots])
  have ac : a ≠ c := fun h => cn (by simp [h])
  have bc : b ≠ c := fun h => cn (by simp [h])
  have A := tag_root k.ua
  have t : Board p a b c u v w := ⟨A,B,C,k.u2,k.v2,W,⟨ba.symm,ac,bc⟩,⟨k.ne,uw,vw⟩⟩
  obtain ⟨x,wx⟩ := tag_exists p W
  rcases e.rootCases A B C t.abc (tag_root wx) with h|h|h
  · exact e.same t k.ua k.va (h ▸ wx)
  · obtain ⟨m,n,l,_⟩ := e.mixed t k.ua k.va (h ▸ wx)
    exact ⟨m,n,l⟩
  · have t' : Board p a c b u v w := ⟨A,C,B,k.u2,k.v2,W,⟨ac,ba.symm,bc.symm⟩,t.uvw⟩
    obtain ⟨m,n,_,l,_⟩ := e.mixed t' k.ua k.va (h ▸ wx)
    exact ⟨m,n,l⟩

theorem Three.guard (e : Three p) (k : Twins p a u v) :
    Protected p a ∧ ¬ Wide p u a := by
  obtain ⟨b,B,ba⟩ := rootNext p [a] (by simp [e.roots])
  obtain ⟨q,n,_⟩ := e.basic k B (by simpa using ba)
  exact ⟨q,n⟩

theorem Three.narrow (e : Three p) (k : Twins p a u v) (D : p.w d = 2)
    (wide : Wide p d a) : False := by
  by_cases du : d = u
  · subst d
    exact (e.guard k).2 wide
  have new : Twins p a d u := ⟨D,k.u2,du,wide.tag (tag_root k.ua),k.ua⟩
  exact (e.guard new).2 wide

theorem Three.absent (e : Three p) (k : Twins p c h w)
    (t : Board p a b c h v w) (z : Together p {a,b,h,v}) : False := by
  obtain ⟨s,sz,sub⟩ := z
  obtain ⟨A,B,C,H,V,W,⟨ab,ac,bc⟩,⟨hv,hw,vw⟩⟩ := t
  have ah : a ≠ h := by grind
  have av : a ≠ v := by grind
  have bh : b ≠ h := by grind
  have bv : b ≠ v := by grind
  have ch : c ≠ h := by grind
  have cv : c ≠ v := by grind
  have card4 : ({a,b,h,v} : Finset α).card = 4 := by simp [ab,ah,av,bh,bv,hv]
  have val : p.val s = {a,b,h,v} := by
    symm
    apply Finset.eq_of_subset_of_card_le sub
    rw [p.card, card4]
    exact sz
  have n : s.card = 4 := by rw [← p.card, val, card4]
  have m := (e.guard k).1 s n (by
    intro i hi wi
    simp only [val, Finset.mem_insert, Finset.mem_singleton] at hi
    grind)
  simp [val,ac.symm,bc.symm,ch,cv] at m

theorem Three.carrier (e : Three p) (k : Twins p a u v)
    (B : p.w b = 1) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (H : p.w h = 2) (hc : Tag p h c)
    (co : ∀ d, p.w d = 2 → d ≠ h → Tag p d a → Together p {a,b,h,d}) : False := by
  have A := tag_root k.ua
  have C := tag_root hc
  have direct (i j : α) (m : Twins p a i j) (ih : i ≠ h) (jh : j ≠ h) : False := by
    have t : Board p a c b i j h := ⟨A,C,B,m.u2,m.v2,H,⟨ca.symm,ba.symm,cb⟩,⟨m.ne,ih,jh⟩⟩
    exact (e.mixed t m.ua m.va hc).2.2.2.2 ⟨co _ m.u2 ih m.ua,co _ m.v2 jh m.va⟩
  have shared (j : α) (m : Twins p a h j) : False := by
    obtain ⟨w,W,hw,jw⟩ := e.next h j
    obtain ⟨x,wx⟩ := tag_exists p W
    have t : Board p a b c h j w :=
      ⟨A,B,C,H,m.v2,W,⟨ba.symm,ca.symm,cb.symm⟩,⟨m.ne,hw,jw⟩⟩
    rcases e.rootCases A B C t.abc (tag_root wx) with r|r|r
    · exact direct j w ⟨m.v2,W,jw,m.va,r ▸ wx⟩ m.ne.symm hw.symm
    · have f : Board p c a b h j w := ⟨C,A,B,H,m.v2,W,⟨ca,cb,ba.symm⟩,t.uvw⟩
      exact e.diverse f hc m.va (r ▸ wx)
    · exact e.absent ⟨H,W,hw,hc,r ▸ wx⟩ t (co _ m.v2 m.ne.symm m.va)
  by_cases uh : u = h
  · subst u; exact shared v k
  by_cases vh : v = h
  · subst v; exact shared u k.sym
  exact direct u v k uh vh

theorem rules3 (h : Cut p) (num : p.roots.card = 3) (edges : Constraints p) :
    ∃ a, Rules p a := by
  have n := doubleCount p
  have six := h.six
  have e : Three p := ⟨edges,num,by omega⟩
  obtain ⟨a,u,v,k⟩ := e.twins
  refine ⟨a,tag_root k.ua,(e.guard k).1,?_,?_,?_,?_,?_⟩
  · intro d D wide; exact e.narrow k D wide
  · intro d x y D xa ya xy dx dy
    apply e.carrier k (tag_root dy) ya xa xy D dx
    intro i _ _ ia
    exact (ia.both dy).sub (by simp [Finset.insert_subset_iff])
  · intro four; omega
  · intro b h B ba H
    exact (e.basic k B ba).2.2 h H
  · intro b c h B ba ca cb H hc
    exact e.carrier k B ba ca cb H hc

end Colors
end TopK
