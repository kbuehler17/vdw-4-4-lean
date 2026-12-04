module

public import VdW44.Base
public import VdW44.Root
public import VdW44.AP
public import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.Lattice

@[expose] public section


open Set

namespace Green14

def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

/-- An AP of length `m ≥ 1` inside `[1, N]` whose points all have colour `i` under `f`
gives a suitable finset. -/
theorem exists_ap (N m a d : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hd : 0 < d) (hN : a + (m - 1) * d ≤ N)
    (c : Icc 1 N → Fin 2) (i : Fin 2)
    (hc : ∀ j < m, ∀ h : 1 ≤ a + j * d ∧ a + j * d ≤ N, c ⟨a + j * d, h⟩ = i) :
    ∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength m ∧ ∀ x ∈ s, c x = i := by
  classical
  have hb : ∀ j < m, 1 ≤ a + j * d ∧ a + j * d ≤ N := by
    intro j hj
    refine ⟨by omega, ?_⟩
    have : j * d ≤ (m - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  refine ⟨Finset.univ.filter fun x : Icc 1 N => ∃ j < m, x.val = a + j * d, ?_, ?_⟩
  · have hS : ({(s' : ℕ) | s' ∈ (Finset.univ.filter fun x : Icc 1 N => ∃ j < m, x.val = a + j * d)} : Set ℕ)
        = ↑((Finset.range m).image fun n => a + n * d) := by
      ext y
      simp only [Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro ⟨x, ⟨j, hj, hx⟩, rfl⟩
        exact ⟨j, hj, hx.symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨a + j * d, mem_Icc.mpr (hb j hj)⟩, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨a, d, ?_, ?_⟩
    · rw [hS]
      show Set.encard _ = _
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        simp only at hxy
        have : x * d = y * d := by omega
        exact Nat.eq_of_mul_eq_mul_right hd this
    · rw [hS]
      ext y
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_setOf_eq,
        smul_eq_mul, Nat.cast_lt]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, ⟨hj, rfl⟩⟩
      · rintro ⟨j, hj, hjy⟩
        exact ⟨j, hj, hjy⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have := hc j hj (hb j hj)
    convert this using 2
    exact Subtype.ext hxj



theorem ap_extract (N m : ℕ) (s : Finset (Icc 1 N)) (hm : 2 ≤ m)
    (h : ({(s' : ℕ) | s' ∈ s}).IsAPOfLength m) :
    ∃ a d, 0 < d ∧ ∀ j < m, ∃ x ∈ s, (x : ℕ) = a + j * d := by
  obtain ⟨a, d, hcard, heq⟩ := h
  have hmem : ∀ j < m, a + j * d ∈ ({(s' : ℕ) | s' ∈ s} : Set ℕ) := by
    intro j hj
    rw [heq]
    exact ⟨j, by exact_mod_cast hj, by simp⟩
  refine ⟨a, d, ?_, fun j hj => ?_⟩
  · by_contra hd0
    have hd : d = 0 := by omega
    subst hd
    have hsub : ({(s' : ℕ) | s' ∈ s} : Set ℕ) ⊆ {a} := by
      rw [heq]
      rintro y ⟨n, _, rfl⟩
      simp
    have h1 := Set.encard_le_encard hsub
    rw [Set.encard_singleton] at h1
    have h2 : (m : ℕ∞) ≤ 1 := by
      have : ENat.card ({(s' : ℕ) | s' ∈ s} : Set ℕ) = (m : ℕ∞) := hcard
      rw [← this]; exact h1
    have : m ≤ 1 := by exact_mod_cast h2
    omega
  · obtain ⟨x, hx, hxe⟩ := hmem j hj
    exact ⟨x, hx, hxe⟩

theorem upper : 35 ∈ mixedMonoAPGuaranteeSet 4 4 := by
  intro c
  let f : ℕ → Fin 2 := fun x => if h : 1 ≤ x ∧ x ≤ 35 then c ⟨x, mem_Icc.mpr h⟩ else 0
  have hb : VdW44.Bad35 f :=
    VdW44.refute_sound 35 0 0 (by omega) (by simp) VdW44.refute_root f (by intro i hi; omega)
  have hf : ∀ x (h : 1 ≤ x ∧ x ≤ 35), f x = c ⟨x, mem_Icc.mpr h⟩ := by
    intro x h; simp [f, h]
  obtain ⟨i, a, d, ha, hd, hle, hj⟩ := hb
  have hm : ∃ s : Finset (Icc 1 35), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 4 ∧ ∀ x ∈ s, c x = i :=
    exists_ap 35 4 a d (by norm_num) ha hd (by omega) c i
      (fun j hjl h => by rw [← hf _ h]; exact hj j hjl)
  fin_cases i
  · exact Or.inl hm
  · exact Or.inr hm

def gcol (x : ℕ) : Fin 2 := if Nat.testBit 14783751620 (x - 1) then 1 else 0

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 2000 in
theorem noMono0 : ∀ a < 35, ∀ d < 35, 1 ≤ a → 0 < d → a + 3 * d ≤ 34 →
    ¬ (gcol a = 0 ∧ gcol (a + d) = 0 ∧ gcol (a + 2 * d) = 0 ∧ gcol (a + 3 * d) = 0) := by decide +kernel

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 2000 in
theorem noMono1 : ∀ a < 35, ∀ d < 35, 1 ≤ a → 0 < d → a + 3 * d ≤ 34 →
    ¬ (gcol a = 1 ∧ gcol (a + d) = 1 ∧ gcol (a + 2 * d) = 1 ∧ gcol (a + 3 * d) = 1) := by decide +kernel

theorem lower (N : ℕ) (hN : N < 35) : N ∉ mixedMonoAPGuaranteeSet 4 4 := by
  intro hmem
  have key := hmem (fun x => gcol x.val)
  have gen : ∀ (i : Fin 2) (s : Finset (Icc 1 N)), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength 4 →
      (∀ x ∈ s, gcol x.val = i) → False := by
    intro i s hs hc
    obtain ⟨a, d, hd, hx⟩ := ap_extract N 4 s (by norm_num) hs
    have e : ∀ j < 4, 1 ≤ a + j * d ∧ a + j * d ≤ N ∧ gcol (a + j * d) = i := by
      intro j hj
      obtain ⟨x, hxs, hxe⟩ := hx j hj
      have := hc x hxs
      have hx2 := x.2
      rw [mem_Icc] at hx2
      rw [← hxe]
      exact ⟨hx2.1, hx2.2, this⟩
    have e0 := e 0 (by norm_num)
    have e1 := e 1 (by norm_num)
    have e2 := e 2 (by norm_num)
    have e3 := e 3 (by norm_num)
    simp only [zero_mul, add_zero, one_mul] at e0 e1
    fin_cases i
    · exact noMono0 a (by omega) d (by omega) (by omega) hd (by omega)
        ⟨e0.2.2, e1.2.2, e2.2.2, e3.2.2⟩
    · exact noMono1 a (by omega) d (by omega) (by omega) hd (by omega)
        ⟨e0.2.2, e1.2.2, e2.2.2, e3.2.2⟩
  rcases key with ⟨s, hs, hc⟩ | ⟨s, hs, hc⟩
  · exact gen 0 s hs hc
  · exact gen 1 s hs hc

theorem W_4_4_aux : W 4 4 = 35 := by
  have hne : (mixedMonoAPGuaranteeSet 4 4).Nonempty := ⟨35, upper⟩
  unfold W
  apply le_antisymm (Nat.sInf_le upper)
  by_contra hlt
  push Not at hlt
  exact lower _ hlt (Nat.sInf_mem hne)

end Green14
