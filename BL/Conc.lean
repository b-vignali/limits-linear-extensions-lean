module

public import BL.Finite

/-!
# Concentration of the average over the first `j` elements, for functions bounded by `C`
-/

@[expose] public section

open Finset

namespace BL

open CP.Stanley Classical

variable {β : Type*} [Fintype β] [DecidableEq β] [PartialOrder β]

lemma mean_affine {k l : ℕ} (Φ : (Fin k → β) → ℝ) (a b : ℝ) {D : Finset β} (hD : D.card = k + l) :
    mean k l (fun u => a * Φ u + b) D = a * mean k l Φ D + b := by
  have := card_LX_pos hD
  unfold mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma abs_mean_le {k l : ℕ} {Φ : (Fin k → β) → ℝ} {C : ℝ} (hΦ : ∀ u, |Φ u| ≤ C) {D : Finset β}
    (hD : D.card = k + l) : |mean k l Φ D| ≤ C := by
  unfold mean
  rw [abs_div, abs_of_pos (card_LX_pos hD), div_le_iff₀ (card_LX_pos hD)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ => hΦ _).trans ?_)
  simp [mul_comm]

/-- First absolute moment, from Theorem 1.3 and the Cauchy–Schwarz inequality. -/
lemma abs_moment {k l r : ℕ} (hj : 0 < k + l) (hm : Fintype.card β = k + l + r)
    (Φ : (Fin k → β) → ℝ) (h0 : ∀ u, 0 ≤ Φ u) (h1 : ∀ u, Φ u ≤ 1) :
    ∑ σ ∈ (linearExtensions : Finset (β ≃ Fin (k + l + r))), |mean k l Φ (Dj (k + l) σ) - mean k (l + r) Φ univ|
      ≤ (k : ℝ) / √(k + l : ℕ) * (linearExtensions : Finset (β ≃ Fin (k + l + r))).card := by
  have hD : (Finset.univ : Finset β).card = k + l + r := by rw [card_univ, hm]
  have hcard : ((linearExtensions : Finset (β ≃ Fin (k + l + r))).card : ℝ) =
      (LX (k + l + r) (Finset.univ : Finset β)).card := by
    have := sum_LE_words hm fun _ => 1
    simpa using this
  have h := (decoupling_words hj Φ h0 h1 r Finset.univ hD).2
  rw [← sum_LE_words hm fun w => (mean k l Φ (pref w) - mean k (l + r) Φ Finset.univ) ^ 2,
    ← hcard] at h
  simp only [pref_symm] at h
  set L := (linearExtensions : Finset (β ≃ Fin (k + l + r)))
  set Y := fun σ : β ≃ Fin (k + l + r) => mean k l Φ (Dj (k + l) σ) - mean k (l + r) Φ univ
  have hj' : (0 : ℝ) < (k + l : ℕ) := by exact_mod_cast hj
  have cs := sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℝ)) (fun σ => |Y σ|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at cs
  refine le_of_sq_le_sq ?_ (by positivity)
  refine cs.trans ?_
  have hb : (k : ℝ) ^ 2 * (1 / (k + l : ℕ) - 1 / (k + l + r : ℕ)) ≤ (k : ℝ) ^ 2 / (k + l : ℕ) := by
    have : (0 : ℝ) ≤ 1 / (k + l + r : ℕ) := by positivity
    rw [div_eq_mul_one_div ((k : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  calc (L.card : ℝ) * ∑ σ ∈ L, Y σ ^ 2 ≤ L.card * (L.card * ((k : ℝ) ^ 2 / (k + l : ℕ))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt hj'.le]; ring

/-- **Concentration**: for a uniform linear extension of any finite poset with at least `j`
elements, the average of `Φ` over the orderings of the first `j` elements is nearly constant. -/
theorem conc (k : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ (β : Type) [Fintype β] [DecidableEq β] [PartialOrder β] (m : ℕ),
      Fintype.card β = m → k + l ≤ m → (linearExtensions : Finset (β ≃ Fin m)).Nonempty →
      ∀ Φ : (Fin k → β) → ℝ, (∀ u, |Φ u| ≤ C) →
        ∃ c, |c| ≤ C ∧ ∑ σ ∈ (linearExtensions : Finset (β ≃ Fin m)), |mean k l Φ (Dj (k + l) σ) - c|
          ≤ ε * (linearExtensions : Finset (β ≃ Fin m)).card := by
  set B := C + 1
  have hB : 0 < B := by positivity
  refine ⟨⌈(2 * B * k / ε) ^ 2⌉₊ + 1, fun l hl β _ _ _ m hm hj _ Φ hΦ => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hD : (Finset.univ : Finset β).card = k + (l + r) := by rw [card_univ, hm]; omega
  have hl' : (2 * B * k / ε) ^ 2 ≤ (k + l : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ k + l))
  have hj0 : (0 : ℝ) < (k + l : ℕ) := by exact_mod_cast (by omega : 0 < k + l)
  have hs : 2 * B * k / ε ≤ √(k + l : ℕ) := Real.le_sqrt_of_sq_le hl'
  have hs0 : 0 < √((k + l : ℕ) : ℝ) := Real.sqrt_pos.2 hj0
  have hk : 2 * B * (k / √(k + l : ℕ)) ≤ ε := by
    rw [div_le_iff₀ hε] at hs
    rw [← mul_div_assoc, div_le_iff₀ hs0]; linarith
  refine ⟨mean k (l + r) Φ univ, abs_mean_le hΦ hD, ?_⟩
  set h : (Fin k → β) → ℝ := fun u => 1 / (2 * B) * Φ u + 1 / 2
  have hb : ∀ u, |1 / (2 * B) * Φ u| ≤ 1 / 2 := fun u => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * B)), one_div, inv_mul_le_iff₀ (by positivity)]
    have := hΦ u
    simp only [B]; linarith
  have key := abs_moment (β := β) (k := k) (l := l) (r := r) (by omega) hm h
    (fun u => by have := (abs_le.1 (hb u)).1; simp only [h]; linarith)
    (fun u => by have := (abs_le.1 (hb u)).2; simp only [h]; linarith)
  have e : ∀ σ : β ≃ Fin (k + l + r), |mean k l Φ (Dj (k + l) σ) - mean k (l + r) Φ univ| =
      2 * B * |mean k l h (Dj (k + l) σ) - mean k (l + r) h univ| := by
    intro σ
    rw [mean_affine Φ _ _ (card_Dj hj σ), mean_affine Φ _ _ hD, add_sub_add_right_eq_sub, ← mul_sub,
      abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * B))]
    field_simp
  simp only [e]
  rw [← Finset.mul_sum]
  calc _ ≤ 2 * B * ((k : ℝ) / √(k + l : ℕ) * (linearExtensions : Finset (β ≃ Fin (k + l + r))).card) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 * B * (k / √(k + l : ℕ)) * (linearExtensions : Finset (β ≃ Fin (k + l + r))).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)

end BL
