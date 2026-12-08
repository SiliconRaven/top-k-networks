import TopK.Finite.Clique
namespace TopK.Finite

/-- Complement only on the rows selected by m. -/
def flip (m x : Nat) := m ^^^ (x &&& m)

theorem flip_and (m a c) : flip m (a &&& c) = flip m a ||| flip m c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [flip,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases m.testBit i <;> cases a.testBit i <;> cases c.testBit i <;> rfl

theorem flip_or (m a c) : flip m (a ||| c) = flip m a &&& flip m c := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [flip,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases m.testBit i <;> cases a.testBit i <;> cases c.testBit i <;> rfl

def weight (i : Nat) (xs : List Nat) := (xs.filter (fun x => x.testBit i)).length

def Full (m : Nat) (xs : List Nat) := ∀ i, m.testBit i = true → weight i xs = 4

theorem weight_cons (i a xs) : weight i (a::xs) = weight i xs +
    (if a.testBit i then 1 else 0) := by
  cases h : a.testBit i <;> simp [weight,h]

theorem weight_le (i xs) : weight i xs ≤ live xs := by
  induction xs with
  | nil => simp [weight,live]
  | cons a xs ih =>
    rw [weight_cons,live_cons]
    by_cases h : a=0
    · simpa [h] using ih
    split <;> omega

theorem weight_full (i xs) (h : live xs ≤ weight i xs) :
    ∀ a ∈ xs, a ≠ 0 → a.testBit i = true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [weight_cons,live_cons] at h
    have t := weight_le i xs
    have j : a ≠ 0 → a.testBit i = true := by
      intro n
      cases e : a.testBit i <;> simp_all; omega
    have l : live xs ≤ weight i xs := by
      by_cases e : a = 0
      · simpa [e] using h
      · simp [e,j e] at h;omega
    simp only [List.mem_cons]
    intro b p q
    rcases p with rfl | pb
    · exact j q
    · exact ih l b pb q

theorem weight_step {xs ys : List Nat} {a c} (p : xs.Perm (a::c::ys)) (i : Nat) :
    weight i ((a &&& c)::(a ||| c)::ys) = weight i xs := by
  have h : weight i xs = weight i (a::c::ys) := (p.filter _).length_eq
  rw [h]
  simp only [weight_cons, Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases c.testBit i <;> simp

theorem dual_live {m xs} (full : Full m xs) (pos : m.testBit 0 = true)
    (fin : live xs ≤ 4) : live (xs.map (flip m)) + 4 ≤ xs.length := by
  have hz : ∀ a ∈ xs, a ≠ 0 → flip m a = 0 := by
    intro a ha hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [flip,Nat.testBit_xor,Nat.testBit_and]
    cases e : m.testBit i with
    | false => simp
    | true =>
      have hw := full i e
      have ht := weight_full i xs (by omega) a ha hn
      simp [ht]
  have hw := full 0 pos
  have ht := weight_le 0 xs
  have sep : live (xs.map (flip m)) + live xs ≤ xs.length := by
    clear full pos fin hw ht
    induction xs with
    | nil => simp [live]
    | cons a xs ih =>
      have hh := ih (by intro a ha;exact hz a (.tail _ ha))
      by_cases e : a=0
      · simp [e]; split <;> omega
      · simp [e,hz a (.head _) e];omega
  omega

theorem dual_lb {ls m b xs} (u : Clique ls) (pos : m.testBit 0 = true)
    (s : Solvable b xs) (full : Full m xs) :
    score ls (xs.map (flip m)) + 8 ≤ 2*xs.length+b := by
  induction s with
  | @done b xs h =>
    have p := dual_live full pos h
    have q := score_le u (xs.map (flip m))
    omega
  | @step b xs ys a c p h ih =>
    have full' : Full m ((a &&& c)::(a ||| c)::ys) := by
      intro i hi
      rw [weight_step p];exact full i hi
    have z := ih full'
    rw [score_perm ls (p.map _),p.length_eq]
    simp only [List.map_cons,List.length_cons,flip_and,flip_or] at z ⊢
    rw [score_perm ls (List.Perm.swap _ _ _)] at z
    have q := score_step u (flip m a) (flip m c) (ys.map (flip m))
    omega

def fullTest (bits m : Nat) (xs : List Nat) :=
  m.testBit 0 && decide (m < 2^bits) && (List.range bits).all
    (fun i => !m.testBit i || weight i xs == 4)

theorem checkFull {bits m xs} (h : fullTest bits m xs = true) :
    m.testBit 0 = true ∧ Full m xs := by
  simp only [fullTest, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_range,Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1,?_⟩
  intro i p
  by_cases e : i < bits
  · simpa [p] using h.2 i e
  have q : m < 2^i := Nat.lt_of_lt_of_le h.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
  simp [Nat.testBit_lt_two_pow q] at p

def dualTest (bits m b : Nat) (xs : List Nat) :=
  let zs := xs.map (flip m)
  fullTest bits m xs && decide (2 * xs.length+b < live zs + (greedy zs).length + 8)

theorem dual_ok {bits m b xs} (h : dualTest bits m b xs = true) : ¬ Solvable b xs := by
  intro s
  let zs := xs.map (flip m)
  simp only [dualTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hp,hf⟩ := checkFull h.1
  have q := dual_lb (greedy_ok zs).1 hp s hf
  have g := greedy_le zs
  dsimp only [zs] at q g
  omega

end TopK.Finite
