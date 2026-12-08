import TopK.Finite.Model
namespace TopK.Finite

def live (xs : List Nat) : Nat := (xs.filter (fun x => x != 0)).length

theorem live_perm {xs ys : List Nat} (p : xs.Perm ys) : live xs = live ys :=
  (p.filter _).length_eq

@[simp] theorem live_cons (a : Nat) (xs : List Nat) :
    live (a::xs) = live xs + (if a=0 then 0 else 1) := by
  by_cases h : a=0 <;> simp [live, h]

def Clique (ls : List Nat) : Prop := ∀ x ∈ ls, ∀ y ∈ ls, x &&& y ≠ 0

def high (ls : List Nat) (a : Nat) : Bool := ls.any (fun x => a &&& x == x)

theorem high_or {ls a c} (h : high ls a = true) : high ls (a ||| c) = true := by
  simp only [high,List.any_eq_true,beq_iff_eq] at h ⊢
  obtain ⟨x,h,q⟩ := h
  refine ⟨x,h,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  have hz := congrArg (fun u : Nat => u.testBit i) q
  simp only [Nat.testBit_and,Nat.testBit_or] at hz ⊢
  cases ha : a.testBit i <;> cases hx : x.testBit i <;> simp_all

theorem high_inter {ls a c} (u : Clique ls) (h : high ls a = true) (k : high ls c = true) :
    a &&& c ≠ 0 := by
  simp only [high,List.any_eq_true,beq_iff_eq] at h k
  obtain ⟨x,h,q⟩ := h
  obtain ⟨y,k,r⟩ := k
  intro e
  apply u x h y k
  rw [← q,← r]
  have hz : (a &&& x) &&& (c &&& y) = (a &&& c) &&& (x &&& y) := by ac_rfl
  rw [hz,e,Nat.zero_and]

def score (ls xs : List Nat) : Nat := live xs + (xs.filter (high ls)).length

theorem score_perm (ls) {xs ys : List Nat} (p : xs.Perm ys) : score ls xs = score ls ys := by
  unfold score
  rw [live_perm p,(p.filter _).length_eq]

theorem score_step {ls} (u : Clique ls) (a c : Nat) (xs : List Nat) :
    score ls (a::c::xs) ≤ 1 + score ls ((a &&& c)::(a ||| c)::xs) := by
  have h1 : high ls a = true → high ls (a ||| c) = true := high_or
  have h2 : high ls c = true → high ls (a ||| c) = true := by rw [Nat.or_comm];exact high_or
  have h3 := @high_inter ls a c u
  have h4 : a ≤ a ||| c := Nat.left_le_or
  have h5 : c ≤ a ||| c := Nat.right_le_or
  have add (v : Nat) (ys : List Nat) : ((v::ys).filter (high ls)).length =
      (ys.filter (high ls)).length + (if high ls v then 1 else 0) := by
    cases hv : high ls v <;> simp [hv]
  simp only [score,live_cons,add]
  grind

theorem score_le {ls} (u : Clique ls) (xs : List Nat) : score ls xs ≤ 2*live xs := by
  have hz : high ls 0 = false := by
    cases h : high ls 0 with
    | false => rfl
    | true => exact False.elim (high_inter u h h rfl)
  unfold score
  induction xs with
  | nil => simp [live]
  | cons a xs ih =>
    by_cases he : a=0
    · subst a; simpa [hz] using ih
    cases hk : high ls a <;> simp [he,hk] <;> omega

theorem score_lb {ls b xs} (u : Clique ls) (s : Solvable b xs) : score ls xs ≤ b+8 := by
  induction s with
  | @done b xs h =>
    change live xs ≤ 4 at h
    have := score_le u xs
    omega
  | @step b xs ys a c p h ih =>
    rw [score_perm ls p]
    have := score_step u a c ys
    omega


def greedy : List Nat → List Nat
  | [] => []
  | a::xs =>
    let ys := greedy xs
    if a != 0 && ys.all (fun x => a &&& x != 0) then a::ys else ys

theorem greedy_ok (xs) : Clique (greedy xs) ∧ (greedy xs).Sublist xs := by
  induction xs with
  | nil => simp [greedy,Clique]
  | cons a xs ih =>
    rw [greedy]
    split
    next w =>
      simp only [Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at w
      refine ⟨?_, ih.2.cons₂ a⟩
      intro x hx y hy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · simpa using w.1
      · exact w.2 _ hy
      · rw [Nat.and_comm]; exact w.2 _ hx
      · exact ih.1 _ hx _ hy
    next => exact ⟨ih.1,ih.2.cons a⟩

theorem greedy_le (xs) : live xs + (greedy xs).length ≤ score (greedy xs) xs := by
  let ys := greedy xs
  have hh : ys.filter (high ys) = ys := by
    apply List.filter_eq_self.mpr
    intro a ha
    simpa [high] using (show ∃ x ∈ ys, a &&& x = x from ⟨a,ha,Nat.and_self a⟩)
  have sub : ys.Sublist xs := (greedy_ok xs).2
  have h := (sub.filter (high ys)).length_le
  rw [hh] at h
  exact Nat.add_le_add_left h _

theorem greedy_bound {b xs} (h : Solvable b xs) :
    live xs + (greedy xs).length ≤ 8+b :=
  by have h₁ := greedy_le xs; have h₂ := score_lb (greedy_ok xs).1 h; omega

end TopK.Finite
