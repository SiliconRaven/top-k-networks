import TopK.Finite.Clique
namespace TopK.Finite

theorem live_bound {b xs} (h : Solvable b xs) : live xs ≤ b+4 := by
  induction h with
  | done p => exact Nat.le_trans p (by omega)
  | @step n xs ys a c p h ih =>
    rw [live_perm p]
    simp only [live_cons] at ih ⊢
    have hz : a ||| c = 0 → a=0 := by
      intro e
      have q := @Nat.left_le_or a c
      omega
    split <;> split <;> split at ih <;> split at ih <;> omega

def inactive (a c : Nat) : Bool :=
  let lo := a &&& c
  (lo == a && (a ||| c) == c) || (lo == c && (a ||| c) == a)

theorem inactive_symm (a c : Nat) : inactive a c = inactive c a := by
  simp [inactive, Nat.and_comm a c, Nat.or_comm a c, Bool.or_comm]

theorem Solvable.first {n xs} (h : Solvable n xs) (large : 4 < live xs) :
    ∃ a c ys, xs.Perm (a::c::ys) ∧ inactive a c = false ∧
      Solvable (n-1) ((a &&& c)::(a ||| c)::ys) := by
  induction n generalizing xs with
  | zero => have := live_bound h; omega
  | succ n ih =>
    cases h with
    | done p => change live _ ≤ 4 at p; omega
    | @step _ _ ys a c p h =>
      cases hi : inactive a c with
      | false => exact ⟨a,c,ys,p,hi,h⟩
      | true =>
        simp only [inactive, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi
        have smaller : Solvable n xs := by
          rcases hi with ⟨q,r⟩ | ⟨q,r⟩
          · rw [q,r] at h; exact h.perm p.symm
          · rw [q,r] at h; exact h.perm ((List.Perm.swap _ _ _).trans p.symm)
        obtain ⟨u,v,l,e,f,g⟩ := ih smaller large
        exact ⟨u,v,l,e,f,g.mono (by omega)⟩

def seconds (f : Nat → Nat → List Nat → Bool) (acc : List Nat) (a : Nat) :
    List Nat → Bool
  | [] => true
  | c :: xs => f a c (xs ++ acc) && seconds f (c::acc) a xs

def pairs (f : Nat → Nat → List Nat → Bool) (acc : List Nat) : List Nat → Bool
  | [] => true
  | a :: xs => seconds f acc a xs && pairs f (a::acc) xs

theorem seconds_ok {f acc xs a c ys} (h : seconds f acc a xs = true)
    (p : xs.Perm (c::ys)) :
    ∃ us, us.Perm (ys ++ acc) ∧ f a c us = true := by
  induction xs generalizing acc ys with
  | nil => simp at p
  | cons e xs ih =>
    simp only [seconds, Bool.and_eq_true] at h
    by_cases hc : e=c
    · subst e
      exact ⟨_, (p.cons_inv.append (.refl acc)), h.1⟩
    have hm : e ∈ ys := by
      have := p.mem_iff.mp (List.mem_cons_self (a:=e) (l:=xs))
      simpa [hc] using this
    have pq := List.perm_cons_erase hm
    have p' := (p.trans ((pq.cons c).trans (.swap _ _ _))).cons_inv
    obtain ⟨us,r,d⟩ := ih h.2 p'
    exact ⟨us,(r.trans List.perm_middle).trans (pq.symm.append (.refl acc)),d⟩

theorem pairs_ok {f acc xs a c ys} (h : pairs f acc xs = true)
    (p : xs.Perm (a::c::ys)) :
    ∃ us, us.Perm (ys ++ acc) ∧ (f a c us = true ∨ f c a us = true) := by
  induction xs generalizing acc ys with
  | nil => simp at p
  | cons e xs ih =>
    simp only [pairs, Bool.and_eq_true] at h
    by_cases ha : e=a
    · subst e
      obtain ⟨us,r,d⟩ := seconds_ok h.1 p.cons_inv
      exact ⟨us,r,Or.inl d⟩
    by_cases hc : e=c
    · subst e
      obtain ⟨us,r,d⟩ := seconds_ok h.1 (p.trans (.swap _ _ _)).cons_inv
      exact ⟨us,r,Or.inr d⟩
    have hm : e ∈ ys := by
      have := p.mem_iff.mp (List.mem_cons_self (a:=e) (l:=xs))
      simpa [ha,hc] using this
    have pq := List.perm_cons_erase hm
    have p' := (p.trans (((pq.cons c).cons a).trans
      (((List.Perm.swap _ _ _).cons a).trans (.swap _ _ _)))).cons_inv
    obtain ⟨us,r,d⟩ := ih h.2 p'
    exact ⟨us,(r.trans List.perm_middle).trans (pq.symm.append (.refl acc)),d⟩

def block : Nat → List Nat → Bool
  | 0, xs => decide (4 < live xs)
  | n+1, xs =>
    if live xs > n+5 then true
    else if live xs ≤ 4 then false
    else if live xs + (greedy xs).length > n+9 then true
    else pairs (fun a c ys => inactive a c || block n ((a &&& c)::(a ||| c)::ys)) [] xs

theorem block_ok {b xs} (h : block b xs = true) : ¬ Solvable b xs := by
  intro g
  have H := live_bound g
  induction b generalizing xs with
  | zero => simp [block] at h; omega
  | succ n ih =>
    have big : ¬ live xs > n+5 := by omega
    simp only [block, if_neg big] at h
    by_cases small : live xs ≤ 4
    · simp [small] at h
    have hcl := greedy_bound g
    have cl : ¬ live xs + (greedy xs).length > n+9 := by omega
    rw [if_neg small,if_neg cl] at h
    obtain ⟨a,c,ys,p,d,e⟩ := g.first (by omega)
    obtain ⟨us,r,v⟩ := pairs_ok h p
    simp only [List.append_nil] at r
    simp only [inactive_symm c a, d, Bool.false_or, Nat.and_comm c a, Nat.or_comm c a,
      or_self] at v
    have q := e.perm ((r.symm.cons _).cons _)
    exact ih v q (live_bound q)

end TopK.Finite
