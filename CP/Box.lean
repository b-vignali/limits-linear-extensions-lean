module

public import Mathlib
public import CP.Volume

/-!
# Boxes of positive volume inside order polytopes

For a finite subposet `s` and `0 ≤ α₀ ≤ β₀ ≤ 1`, the box `boxC s α₀ β₀` is a product of
closed intervals. Coordinate `i` ranges over
`[α₀ + (β₀-α₀)·rk i/(|s|+1), α₀ + (β₀-α₀)·(rk i + ½)/(|s|+1)]`, where `rk i` is the number
of strict predecessors of `i` in `s`. The box lies in the order polytope `OPs s`, all its
coordinates lie in `[α₀, β₀]`, and its volume is positive when `α₀ < β₀`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace CP

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

open Classical in
/-- Number of strict predecessors of `i` inside `s`. -/
noncomputable def rk (s : Finset α) (i : s) : ℕ :=
  (Finset.univ.filter fun j : s => (j : α) < i).card

lemma rk_lt_of_lt {s : Finset α} {i j : s} (h : (i : α) < j) : rk s i < rk s j := by
  classical
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun k hk => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h
  · have hi : i ∈ Finset.univ.filter fun k : s => (k : α) < j :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    have := hsub hi
    simp at this

lemma rk_le (s : Finset α) (i : s) : rk s i ≤ s.card := by
  classical
  unfold rk
  refine (Finset.card_filter_le _ _).trans ?_
  simp

lemma rk_div_le (s : Finset α) (i : s) : ((rk s i : ℝ) + 1/2) / (s.card + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : (rk s i : ℝ) ≤ s.card := by exact_mod_cast rk_le s i
  linarith

/-- The box. -/
noncomputable def boxC (s : Finset α) (α₀ β₀ : ℝ) : Set (s → ℝ) :=
  Set.pi univ fun i =>
    Icc (α₀ + (β₀ - α₀) * ((rk s i : ℝ) / (s.card + 1)))
      (α₀ + (β₀ - α₀) * (((rk s i : ℝ) + 1/2) / (s.card + 1)))

lemma measurableSet_boxC (s : Finset α) (α₀ β₀ : ℝ) : MeasurableSet (boxC s α₀ β₀) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma volume_boxC_ne_zero (s : Finset α) {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) :
    volume (boxC s α₀ β₀) ≠ 0 := by
  rw [boxC, volume_pi_pi, Finset.prod_ne_zero_iff]
  intro i _
  rw [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  have hK : (0:ℝ) < s.card + 1 := by positivity
  have h1 : (rk s i : ℝ) / (s.card + 1) < ((rk s i : ℝ) + 1/2) / (s.card + 1) :=
    div_lt_div_of_pos_right (by linarith) hK
  have h3 : 0 < β₀ - α₀ := by linarith
  have := mul_lt_mul_of_pos_left h1 h3
  linarith

lemma boxC_bounds (s : Finset α) {α₀ β₀ : ℝ} (hαβ : α₀ ≤ β₀) {f : s → ℝ}
    (hf : f ∈ boxC s α₀ β₀) (i : s) : α₀ ≤ f i ∧ f i ≤ β₀ := by
  have hi := hf i (mem_univ i)
  have hc : 0 ≤ β₀ - α₀ := by linarith
  have h0 : 0 ≤ (rk s i : ℝ) / (s.card + 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (rk_div_le s i) hc
  have h2 := mul_nonneg hc h0
  constructor
  · linarith [hi.1]
  · linarith [hi.2]

lemma boxC_subset (s : Finset α) {α₀ β₀ : ℝ} (hα₀ : 0 ≤ α₀) (hαβ : α₀ ≤ β₀) (hβ₀ : β₀ ≤ 1) :
    boxC s α₀ β₀ ⊆ OPs s := by
  intro f hf
  refine ⟨fun i => ⟨hα₀.trans (boxC_bounds s hαβ hf i).1, (boxC_bounds s hαβ hf i).2.trans hβ₀⟩,
    fun i j hij => ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · exact le_rfl
  have hlt : (i : α) < j := lt_of_le_of_ne hij (fun h => hne (Subtype.ext h))
  have hr' : (rk s i : ℝ) + 1 ≤ rk s j := by exact_mod_cast rk_lt_of_lt hlt
  have hK : (0:ℝ) < s.card + 1 := by positivity
  have hc : 0 ≤ β₀ - α₀ := by linarith
  have h2 : ((rk s i : ℝ) + 1/2) / (s.card + 1) ≤ (rk s j : ℝ) / (s.card + 1) :=
    div_le_div_of_nonneg_right (by linarith) hK.le
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have hi := (hf i (mem_univ i)).2
  have hj := (hf j (mem_univ j)).1
  linarith

/-- Every order polytope has positive volume. -/
lemma volume_OPs_ne_zero (s : Finset α) : volume (OPs s) ≠ 0 := fun h =>
  volume_boxC_ne_zero s zero_lt_one
    (measure_mono_null (boxC_subset s le_rfl zero_le_one le_rfl) h)

end CP
