module

public import Mathlib

/-!
# Chebyshev's integral inequality in `ℝ≥0∞` form

For two antitone functions `f g : ℝ → ℝ≥0∞` and a measure `μ` of total mass `1`,
`(∫⁻ f) * (∫⁻ g) ≤ ∫⁻ f * g`.  Proof: the pointwise rearrangement inequality
`f s * g t + f t * g s ≤ f s * g s + f t * g t`, integrated over `μ ⊗ μ`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CP

/-- Pointwise rearrangement inequality for two antitone functions, without subtraction. -/
lemma rearr {f g : ℝ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (s t : ℝ) :
    f s * g t + f t * g s ≤ f s * g s + f t * g t := by
  have key : ∀ s t : ℝ, s ≤ t → f s * g t + f t * g s ≤ f s * g s + f t * g t := by
    intro s t hst
    obtain ⟨α, hα⟩ := le_iff_exists_add.1 (hf hst)
    obtain ⟨β, hβ⟩ := le_iff_exists_add.1 (hg hst)
    rw [hα, hβ]
    have : (f t + α) * g t + f t * (g t + β) + α * β = (f t + α) * (g t + β) + f t * g t := by ring
    calc (f t + α) * g t + f t * (g t + β)
        ≤ (f t + α) * g t + f t * (g t + β) + α * β := le_self_add
      _ = (f t + α) * (g t + β) + f t * g t := this
  rcases le_total s t with h | h
  · exact key s t h
  · have := key t s h
    calc f s * g t + f t * g s = f t * g s + f s * g t := add_comm _ _
      _ ≤ f t * g t + f s * g s := this
      _ = f s * g s + f t * g t := add_comm _ _

/-- Chebyshev's integral inequality for antitone functions and a probability measure. -/
theorem chebyshev_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) :
    (∫⁻ s, f s ∂μ) * (∫⁻ s, g s ∂μ) ≤ ∫⁻ s, f s * g s ∂μ := by
  have mf : Measurable f := hf.measurable
  have mg : Measurable g := hg.measurable
  have mfg : Measurable fun s => f s * g s := mf.mul mg
  -- integrate the pointwise inequality twice
  have h2 : ∫⁻ s, ∫⁻ t, (f s * g t + f t * g s) ∂μ ∂μ
      ≤ ∫⁻ s, ∫⁻ t, (f s * g s + f t * g t) ∂μ ∂μ :=
    lintegral_mono fun s => lintegral_mono fun t => rearr hf hg s t
  have eL : ∫⁻ s, ∫⁻ t, (f s * g t + f t * g s) ∂μ ∂μ
      = 2 * ((∫⁻ s, f s ∂μ) * (∫⁻ s, g s ∂μ)) := by
    have : ∀ s, ∫⁻ t, (f s * g t + f t * g s) ∂μ = f s * ∫⁻ t, g t ∂μ + (∫⁻ t, f t ∂μ) * g s := by
      intro s
      rw [lintegral_add_left (mg.const_mul _), lintegral_const_mul _ mg, lintegral_mul_const _ mf]
    simp_rw [this]
    rw [lintegral_add_left (mf.mul_const _), lintegral_mul_const _ mf, lintegral_const_mul _ mg]
    ring
  have eR : ∫⁻ s, ∫⁻ t, (f s * g s + f t * g t) ∂μ ∂μ = 2 * ∫⁻ s, f s * g s ∂μ := by
    have : ∀ s, ∫⁻ t, (f s * g s + f t * g t) ∂μ = f s * g s + ∫⁻ t, f t * g t ∂μ := by
      intro s
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    simp_rw [this]
    rw [lintegral_add_left mfg, lintegral_const, measure_univ, mul_one]
    ring
  rw [eL, eR] at h2
  have h2' : (2:ℝ≥0∞) ≠ 0 := two_ne_zero
  have h3' : (2:ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  calc (∫⁻ s, f s ∂μ) * (∫⁻ s, g s ∂μ)
      = 2⁻¹ * (2 * ((∫⁻ s, f s ∂μ) * (∫⁻ s, g s ∂μ))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2' h3', one_mul]
    _ ≤ 2⁻¹ * (2 * ∫⁻ s, f s * g s ∂μ) := by gcongr
    _ = ∫⁻ s, f s * g s ∂μ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h2' h3', one_mul]

end CP
