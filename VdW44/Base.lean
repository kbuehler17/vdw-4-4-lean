module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Common

@[expose] public section

namespace VdW44

/-- colour (bit) at 0-indexed position `i` -/
def tb (n i : ℕ) : Bool := n.testBit i

/-- there is a difference `d ≤ b` such that positions `p - d`, `p - 2d`, `p - 3d` have colour `c`
(position `p` is assumed to have colour `c`). -/
def ap4 (n p : ℕ) (c : Bool) : ℕ → Bool :=
  Nat.rec false fun b ih =>
    (decide (3 * (b + 1) ≤ p) && (tb n (p - (b + 1)) == c) && (tb n (p - 2 * (b + 1)) == c)
      && (tb n (p - 3 * (b + 1)) == c)) || ih

/-- new element at position `p` with colour `c` (already stored in `n`) closes a monochromatic AP -/
def closes (n p : ℕ) (c : Bool) : Bool := ap4 n p c (p / 3)

def child (refute : ℕ → ℕ → Bool) (n p : ℕ) (c : Bool) : Bool :=
  let n' := if c then Nat.pow 2 p + n else n
  closes n' p c || refute n' (p + 1)

/-- `refute fuel n p` : every extension of the colouring `n` of positions `< p` to `p + fuel`
positions contains a monochromatic AP ending at a new position. -/
def refute (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih n p => child ih n p false && child ih n p true) fuel

def Bad35 (f : ℕ → Fin 2) : Prop :=
  ∃ i : Fin 2, ∃ a d, 0 < a ∧ 0 < d ∧ a + 3 * d ≤ 35 ∧ ∀ j < 4, f (a + j * d) = i

/-- `f` agrees with the bits of `n` on the positions `1..k` -/
def Match (f : ℕ → Fin 2) (n k : ℕ) : Prop :=
  ∀ i, i < k → f (i + 1) = if tb n i then 1 else 0

theorem hq_aux (f : ℕ → Fin 2) (n k : ℕ) (hf : Match f n k) (c : Bool) :
    ∀ q, q < k → tb n q = c → f (q + 1) = if c then 1 else 0 := by
  intro q hq h; rw [hf q hq, h]

theorem ap4_sound (f : ℕ → Fin 2) (n p : ℕ) (hp : p < 35) (hf : Match f n (p + 1))
    (c : Bool) (hc : tb n p = c) : ∀ b, ap4 n p c b = true → Bad35 f := by
  intro b
  induction b with
  | zero => intro h; simp [ap4] at h
  | succ b ih =>
    intro h
    simp only [ap4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | h
    · refine ⟨if c then 1 else 0, p + 1 - 3 * (b + 1), b + 1, by omega, by omega, by omega, ?_⟩
      intro j hj
      have hq := hq_aux f n (p + 1) hf c
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · have := hq (p - 3 * (b + 1)) (by omega) h4
        have e : p + 1 - 3 * (b + 1) + 0 * (b + 1) = p - 3 * (b + 1) + 1 := by omega
        rw [e]; exact this
      · have := hq (p - 2 * (b + 1)) (by omega) h3
        have e : p + 1 - 3 * (b + 1) + 1 * (b + 1) = p - 2 * (b + 1) + 1 := by omega
        rw [e]; exact this
      · have := hq (p - (b + 1)) (by omega) h2
        have e : p + 1 - 3 * (b + 1) + 2 * (b + 1) = p - (b + 1) + 1 := by omega
        rw [e]; exact this
      · have := hq p (by omega) hc
        have e : p + 1 - 3 * (b + 1) + 3 * (b + 1) = p + 1 := by omega
        rw [e]; exact this
    · exact ih h

theorem pow_eq' (p : ℕ) : Nat.pow 2 p = 2 ^ p := by simp [Nat.pow_eq]

theorem match_ext (f : ℕ → Fin 2) (n p : ℕ) (hn : n < 2 ^ p) (hf : Match f n p) (c : Bool)
    (hc : f (p + 1) = if c then 1 else 0) :
    Match f (if c then Nat.pow 2 p + n else n) (p + 1) := by
  rw [pow_eq']
  intro i hi
  by_cases hik : i < p
  · rw [hf i hik]
    unfold tb
    cases c
    · simp
    · simp only [ite_true]
      rw [Nat.testBit_two_pow_add_gt hik]
  · have : i = p := by omega
    subst this
    rw [hc]
    unfold tb
    cases c
    · simp [Nat.testBit_lt_two_pow hn]
    · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hn]

theorem closes_sound (f : ℕ → Fin 2) (n p : ℕ) (hp : p < 35) (c : Bool)
    (hf : Match f (if c then Nat.pow 2 p + n else n) (p + 1)) (hn : n < 2 ^ p)
    (h : closes (if c then Nat.pow 2 p + n else n) p c = true) : Bad35 f := by
  have hb : tb (if c then Nat.pow 2 p + n else n) p = c := by
    rw [pow_eq']; unfold tb
    cases c
    · simp [Nat.testBit_lt_two_pow hn]
    · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hn]
  exact ap4_sound f _ p hp hf c hb _ h

theorem refute_sound : ∀ (fuel n p : ℕ), p + fuel = 35 → n < 2 ^ p → refute fuel n p = true →
    ∀ f : ℕ → Fin 2, Match f n p → Bad35 f := by
  intro fuel
  induction fuel with
  | zero => intro n p _ _ h; simp [refute] at h
  | succ fuel ih =>
    intro n p hk hn h f hf
    have h' : child (refute fuel) n p false = true ∧ child (refute fuel) n p true = true := by
      simpa [refute, Bool.and_eq_true] using h
    have hlt : ∀ c : Bool, (if c then Nat.pow 2 p + n else n) < 2 ^ (p + 1) := by
      intro c; rw [pow_eq', pow_succ]; cases c <;> simp <;> omega
    have key : ∀ c : Bool, child (refute fuel) n p c = true → f (p + 1) = (if c then 1 else 0) →
        Bad35 f := by
      intro c hc hfc
      have hm := match_ext f n p hn hf c hfc
      simp only [child, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact closes_sound f n p (by omega) c hm hn hc
      · exact ih _ (p + 1) (by omega) (hlt c) hc f hm
    rcases Fin.exists_fin_two.mp ⟨f (p + 1), rfl⟩ with h2 | h2
    · exact key false h'.1 (by simpa using h2)
    · exact key true h'.2 (by simpa using h2)

theorem step (fuel n p : ℕ) (h0 : child (refute fuel) n p false = true)
    (h1 : child (refute fuel) n p true = true) : refute (fuel + 1) n p = true := by
  show (child (refute fuel) n p false && child (refute fuel) n p true) = true
  rw [h0, h1]; rfl

def nxt (n p : ℕ) (c : Bool) : ℕ := if c then Nat.pow 2 p + n else n

theorem child_rec' (r : ℕ → ℕ → Bool) (n p : ℕ) (c : Bool) (n2 : ℕ) (e : nxt n p c = n2)
    (h : r n2 (p + 1) = true) : child r n p c = true := by
  show (closes (if c then Nat.pow 2 p + n else n) p c || r (if c then Nat.pow 2 p + n else n) (p + 1)) = true
  have : (if c then Nat.pow 2 p + n else n) = n2 := e
  rw [this, h]; simp

theorem child_closes2 (r : ℕ → ℕ → Bool) (n p : ℕ) (c : Bool) (n2 : ℕ) (e : nxt n p c = n2)
    (h : closes n2 p c = true) : child r n p c = true := by
  show (closes (if c then Nat.pow 2 p + n else n) p c || r (if c then Nat.pow 2 p + n else n) (p + 1)) = true
  have : (if c then Nat.pow 2 p + n else n) = n2 := e
  rw [this, h]; rfl

end VdW44
