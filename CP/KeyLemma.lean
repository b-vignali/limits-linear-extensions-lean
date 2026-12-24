module

public import Mathlib
public import CP.Cheb

/-!
# The key lemma of the proof of Chan–Pak Conjecture 8.1

Let `V : ℝ × ℝ → ℝ` with `0 ≤ V ≤ 1`, `V (0,1) = 1`, measurable, and such that every strict
superlevel set `{p ∈ [0,1]² | τ < V p}` is convex. Then
`∬_{0 ≤ a ≤ b ≤ 1} V ≥ ½ · (∫₀¹ V(a,1) da) · (∫₀¹ V(0,b) db)`.

Proof (layer cake + triangle + Chebyshev):
* `Xs τ = {a ∈ [0,1] | τ < V(a,1)}` and `Ys τ = {b ∈ [0,1] | τ < V(0,b)}` are intervals
  containing `0`, resp. `1`, of lengths `X τ`, `Y τ`;
* by convexity the superlevel set contains the triangle with vertices `(0,1)`, `(X,1)`,
  `(0,1-Y)`, which lies in `{a ≤ b}` and has area `X Y / 2`;
* integrate in `τ` and apply Chebyshev's inequality to the antitone functions `X`, `Y`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CP

/-- The unit square `[0,1]²`. -/
def sq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The triangle `{0 ≤ a ≤ b ≤ 1}`. -/
def T : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

/-- Hypotheses of the key lemma. -/
structure KeyHyp (V : ℝ × ℝ → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ V p
  le_one : ∀ p, V p ≤ 1
  top : V (0, 1) = 1
  conv : ∀ τ : ℝ, Convex ℝ {p | p ∈ sq ∧ τ < V p}
  meas : Measurable V

/-- Strict superlevel set inside the square. -/
def R (V : ℝ × ℝ → ℝ) (τ : ℝ) : Set (ℝ × ℝ) := {p | p ∈ sq ∧ τ < V p}
/-- Superlevel set on the top edge `b = 1`. -/
def Xs (V : ℝ × ℝ → ℝ) (τ : ℝ) : Set ℝ := {a | a ∈ Icc (0:ℝ) 1 ∧ τ < V (a, 1)}
/-- Superlevel set on the left edge `a = 0`. -/
def Ys (V : ℝ × ℝ → ℝ) (τ : ℝ) : Set ℝ := {b | b ∈ Icc (0:ℝ) 1 ∧ τ < V (0, b)}
/-- Length of `Xs`. -/
noncomputable def X (V : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ≥0∞ := volume (Xs V τ)
/-- Length of `Ys`. -/
noncomputable def Y (V : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ≥0∞ := volume (Ys V τ)

variable {V : ℝ × ℝ → ℝ}

lemma one_mem_Icc : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
lemma zero_mem_Icc : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩

lemma mk_mem_R_of_Xs {τ a : ℝ} (ha : a ∈ Xs V τ) : ((a, 1) : ℝ × ℝ) ∈ R V τ :=
  ⟨⟨ha.1, one_mem_Icc⟩, ha.2⟩

lemma mk_mem_R_of_Ys {τ b : ℝ} (hb : b ∈ Ys V τ) : ((0, b) : ℝ × ℝ) ∈ R V τ :=
  ⟨⟨zero_mem_Icc, hb.1⟩, hb.2⟩

lemma Xs_convex (h : KeyHyp V) (τ : ℝ) : Convex ℝ (Xs V τ) := by
  intro x hx y hy α β hα hβ hαβ
  have hc := h.conv τ (mk_mem_R_of_Xs hx) (mk_mem_R_of_Xs hy) hα hβ hαβ
  have e : α • ((x, 1) : ℝ × ℝ) + β • ((y, 1) : ℝ × ℝ) = (α • x + β • y, 1) := by
    ext <;> simp [hαβ]
  rw [e] at hc
  exact ⟨hc.1.1, hc.2⟩

lemma Ys_convex (h : KeyHyp V) (τ : ℝ) : Convex ℝ (Ys V τ) := by
  intro x hx y hy α β hα hβ hαβ
  have hc := h.conv τ (mk_mem_R_of_Ys hx) (mk_mem_R_of_Ys hy) hα hβ hαβ
  have e : α • ((0, x) : ℝ × ℝ) + β • ((0, y) : ℝ × ℝ) = (0, α • x + β • y) := by
    ext <;> simp
  rw [e] at hc
  exact ⟨hc.1.2, hc.2⟩

lemma zero_mem_Xs (h : KeyHyp V) {τ : ℝ} (hτ : τ < 1) : (0:ℝ) ∈ Xs V τ :=
  ⟨zero_mem_Icc, by rw [h.top]; exact hτ⟩

lemma one_mem_Ys (h : KeyHyp V) {τ : ℝ} (hτ : τ < 1) : (1:ℝ) ∈ Ys V τ :=
  ⟨one_mem_Icc, by rw [h.top]; exact hτ⟩

/-- Every `a ∈ [0, X τ)` lies in `Xs τ`. -/
lemma mem_Xs_of_lt (h : KeyHyp V) {τ a : ℝ} (hτ : τ < 1) (ha : 0 ≤ a)
    (hlt : ENNReal.ofReal a < X V τ) : a ∈ Xs V τ := by
  by_contra hna
  have hsub : Xs V τ ⊆ Ico 0 a := by
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    by_contra hxa
    push Not at hxa
    exact hna ((Xs_convex h τ).ordConnected.out (zero_mem_Xs h hτ) hx ⟨ha, hxa⟩)
  have hm := measure_mono (μ := volume) hsub
  rw [Real.volume_Ico, sub_zero] at hm
  exact absurd hlt (not_lt.2 hm)

/-- Every `b ∈ (1 - Y τ, 1]` lies in `Ys τ`. -/
lemma mem_Ys_of_lt (h : KeyHyp V) {τ b : ℝ} (hτ : τ < 1) (hb : b ≤ 1)
    (hlt : ENNReal.ofReal (1 - b) < Y V τ) : b ∈ Ys V τ := by
  by_contra hnb
  have hsub : Ys V τ ⊆ Ioc b 1 := by
    intro x hx
    refine ⟨?_, hx.1.2⟩
    by_contra hxb
    push Not at hxb
    exact hnb ((Ys_convex h τ).ordConnected.out hx (one_mem_Ys h hτ) ⟨hxb, hb⟩)
  have hm := measure_mono (μ := volume) hsub
  rw [Real.volume_Ioc] at hm
  exact absurd hlt (not_lt.2 hm)

lemma X_le_one (τ : ℝ) : X V τ ≤ 1 := by
  have hm := measure_mono (μ := volume) (fun a (ha : a ∈ Xs V τ) => ha.1)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hm
  exact hm

lemma Y_le_one (τ : ℝ) : Y V τ ≤ 1 := by
  have hm := measure_mono (μ := volume) (fun a (ha : a ∈ Ys V τ) => ha.1)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hm
  exact hm

lemma X_antitone : Antitone (X V) := by
  intro τ τ' hττ'
  exact measure_mono fun a ha => ⟨ha.1, lt_of_le_of_lt hττ' ha.2⟩

lemma Y_antitone : Antitone (Y V) := by
  intro τ τ' hττ'
  exact measure_mono fun a ha => ⟨ha.1, lt_of_le_of_lt hττ' ha.2⟩

lemma X_eq_zero (h : KeyHyp V) {τ : ℝ} (hτ : 1 ≤ τ) : X V τ = 0 := by
  have : Xs V τ = ∅ := by
    ext a
    simp only [Xs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    exact (h.le_one _).trans hτ
  simp [X, this]

lemma Y_eq_zero (h : KeyHyp V) {τ : ℝ} (hτ : 1 ≤ τ) : Y V τ = 0 := by
  have : Ys V τ = ∅ := by
    ext a
    simp only [Ys, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    exact (h.le_one _).trans hτ
  simp [Y, this]

/-- The triangle with vertices `(0,1)`, `(x,1)`, `(0,1-y)` (as a region between two graphs). -/
noncomputable def tri (x y : ℝ) : Set (ℝ × ℝ) := regionBetween (fun a => 1 - y + y * a / x) (fun _ => (1:ℝ)) (Ico 0 x)

lemma tri_subset (h : KeyHyp V) {τ x y : ℝ} (hτ : τ < 1) (hx : 0 < x) (hy : 0 < y)
    (hX : ENNReal.ofReal x = X V τ) (hY : ENNReal.ofReal y = Y V τ) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    tri x y ⊆ R V τ ∩ T := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  simp only [mem_Ico, mem_Ioo] at ha hb
  obtain ⟨ha0, hax⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  set u := a / x with hu
  set w := (1 - b) / y with hw
  have hu0 : 0 ≤ u := div_nonneg ha0 hx.le
  have hu1 : u < 1 := (div_lt_one hx).2 hax
  have hw0 : 0 < w := div_pos (by linarith) hy
  have hyu : y * u = y * a / x := by rw [hu]; ring
  have hwu : w < 1 - u := by
    rw [hw, div_lt_iff₀ hy]
    nlinarith
  set t := u + w with ht
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  set s := (1 + t) / 2 with hs
  have hs0 : 0 < s := by linarith
  have hts : t < s := by linarith
  have hs1 : s < 1 := by linarith
  -- the three vertices lie in R
  have hA : ((s * x, 1) : ℝ × ℝ) ∈ R V τ := by
    apply mk_mem_R_of_Xs
    apply mem_Xs_of_lt h hτ (by positivity)
    rw [← hX, ENNReal.ofReal_lt_ofReal_iff hx]
    nlinarith
  have hB : ((0, 1 - s * y) : ℝ × ℝ) ∈ R V τ := by
    apply mk_mem_R_of_Ys
    apply mem_Ys_of_lt h hτ (by nlinarith)
    rw [← hY, ENNReal.ofReal_lt_ofReal_iff hy]
    nlinarith
  have hC : ((0, 1) : ℝ × ℝ) ∈ R V τ := ⟨⟨zero_mem_Icc, one_mem_Icc⟩, by rw [h.top]; exact hτ⟩
  have hD := h.conv τ hA hB (div_nonneg hu0 ht0.le) (div_nonneg hw0.le ht0.le)
    (by rw [← add_div, ← ht, div_self ht0.ne'])
  have hP := h.conv τ hD hC (div_nonneg ht0.le hs0.le)
    (show (0:ℝ) ≤ 1 - t / s from sub_nonneg.2 ((div_le_one hs0).2 hts.le))
    (show t / s + (1 - t / s) = 1 by ring)
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have e : (t / s) • ((u / t) • ((s * x, 1) : ℝ × ℝ) + (w / t) • ((0, 1 - s * y) : ℝ × ℝ))
      + (1 - t / s) • ((0, 1) : ℝ × ℝ) = (a, b) := by
    have hs0' : s ≠ 0 := hs0.ne'
    have ht0' : t ≠ 0 := ht0.ne'
    have e1 : (t / s) * ((u / t) * (s * x) + (w / t) * 0) + (1 - t / s) * 0 = u * x := by
      field_simp; ring
    have e1' : u * x = a := by rw [hu]; field_simp
    have e2 : (t / s) * ((u / t) * 1 + (w / t) * (1 - s * y)) + (1 - t / s) * 1 = 1 - w * y := by
      have : u = t - w := by rw [ht]; ring
      rw [this]; field_simp; ring
    have e2' : 1 - w * y = b := by rw [hw]; field_simp; ring
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [e1, e1']
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [e2, e2']
  rw [e] at hP
  refine ⟨hP, ha0, ?_, hb2.le⟩
  -- a ≤ b
  have h1 : y * (1 - u) ≤ 1 - u := by nlinarith
  have h2 : x * u ≤ u := by nlinarith
  have h3 : a = x * u := by rw [hu]; field_simp
  nlinarith

lemma volume_tri {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) : volume (tri x y) = ENNReal.ofReal (x * y / 2) := by
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Ico 0 x) volume := fun f hf =>
    (hf.integrableOn_Icc).mono_set Ico_subset_Icc_self
  rw [tri, Measure.volume_eq_prod, volume_regionBetween_eq_integral (hi _ (by fun_prop))
    (hi _ (by fun_prop)) measurableSet_Ico (fun a _ => ?_)]
  · congr 1
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.le]
    have hfun : ((fun _ => (1:ℝ)) - (fun a => 1 - y + y * a / x)) = fun a => y - y * a / x := by
      funext a; simp only [Pi.sub_apply]; ring
    rw [hfun]
    have hd : ∀ a ∈ uIcc (0:ℝ) x,
        HasDerivAt (fun a : ℝ => y * a - y * a ^ 2 / (2 * x)) (y - y * a / x) a := by
      intro a _
      have h1 := ((hasDerivAt_id a).const_mul y)
      have h2 := ((hasDerivAt_pow 2 a).const_mul y).div_const (2 * x)
      have h3 := h1.sub h2
      convert h3 using 1
      · funext b; simp [Pi.sub_apply]
      · push_cast; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      apply Continuous.intervalIntegrable; fun_prop)]
    field_simp
    ring
  · obtain ⟨ha0, hax⟩ := (by assumption : a ∈ Ico 0 x)
    have : y * a / x ≤ y := by rw [div_le_iff₀ hx]; nlinarith
    linarith

/-- Per level: `½ · X τ · Y τ ≤ |R τ ∩ T|`. -/
lemma tri_bound (h : KeyHyp V) {τ : ℝ} (hτ : τ < 1) :
    2⁻¹ * (X V τ * Y V τ) ≤ volume (R V τ ∩ T) := by
  have hXf : X V τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (X_le_one τ)
  have hYf : Y V τ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Y_le_one τ)
  obtain ⟨x, hx0, hX⟩ : ∃ x : ℝ, 0 ≤ x ∧ ENNReal.ofReal x = X V τ :=
    ⟨_, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hXf⟩
  obtain ⟨y, hy0, hY⟩ : ∃ y : ℝ, 0 ≤ y ∧ ENNReal.ofReal y = Y V τ :=
    ⟨_, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hYf⟩
  have hx1 : x ≤ 1 := ENNReal.ofReal_le_one.1 (hX ▸ X_le_one τ)
  have hy1 : y ≤ 1 := ENNReal.ofReal_le_one.1 (hY ▸ Y_le_one τ)
  rcases hx0.eq_or_lt with hx | hx
  · rw [← hX, ← hx]; simp
  rcases hy0.eq_or_lt with hy | hy
  · rw [← hY, ← hy]; simp
  calc 2⁻¹ * (X V τ * Y V τ) = ENNReal.ofReal (x * y / 2) := by
        rw [← hX, ← hY, ← ENNReal.ofReal_mul hx0, ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
    _ = volume (tri x y) := (volume_tri hx hy0).symm
    _ ≤ volume (R V τ ∩ T) := measure_mono (tri_subset h hτ hx hy hX hY hx1 hy1)

lemma cut_to_unit (F : ℝ → ℝ≥0∞) (hF : ∀ t, 1 ≤ t → F t = 0) :
    ∫⁻ t in Ioi 0, F t ≤ ∫⁻ t in Ioo 0 1, F t := by
  have h0 : ∫⁻ t in Ici 1, F t = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ici (g := fun _ => 0) (fun t ht => hF t ht)]
    simp
  calc ∫⁻ t in Ioi 0, F t ≤ ∫⁻ t in Ioo 0 1 ∪ Ici 1, F t := lintegral_mono_set (fun t ht => by
          rcases lt_or_ge t 1 with h1 | h1
          · exact Or.inl ⟨ht, h1⟩
          · exact Or.inr h1)
    _ ≤ (∫⁻ t in Ioo 0 1, F t) + ∫⁻ t in Ici 1, F t := lintegral_union_le _ _ _
    _ = ∫⁻ t in Ioo 0 1, F t := by rw [h0, add_zero]

instance : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; simp⟩

/-- **Key lemma.** -/
theorem key_lemma (h : KeyHyp V) :
    2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b))))
      ≤ ∫⁻ p in T, ENNReal.ofReal (V p) := by
  have m1 : Measurable fun a : ℝ => V (a, 1) := h.meas.comp (measurable_id.prodMk measurable_const)
  have m2 : Measurable fun b : ℝ => V (0, b) := h.meas.comp (measurable_const.prodMk measurable_id)
  have LX : ∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1)) = ∫⁻ t in Ioi 0, X V t := by
    rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun a => h.nonneg _)
      m1.aemeasurable]
    congr 1; funext t
    rw [Measure.restrict_apply (measurableSet_lt measurable_const m1)]
    congr 1; ext a; simp [Xs, and_comm]
  have LY : ∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b)) = ∫⁻ t in Ioi 0, Y V t := by
    rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun a => h.nonneg _)
      m2.aemeasurable]
    congr 1; funext t
    rw [Measure.restrict_apply (measurableSet_lt measurable_const m2)]
    congr 1; ext a; simp [Ys, and_comm]
  have LT : ∫⁻ p in T, ENNReal.ofReal (V p) = ∫⁻ t in Ioi 0, volume ({p | t < V p} ∩ T) := by
    rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun p => h.nonneg p)
      h.meas.aemeasurable]
    congr 1; funext t
    rw [Measure.restrict_apply (measurableSet_lt measurable_const h.meas)]
  calc 2⁻¹ * ((∫⁻ a in Icc (0:ℝ) 1, ENNReal.ofReal (V (a, 1))) *
        (∫⁻ b in Icc (0:ℝ) 1, ENNReal.ofReal (V (0, b))))
      = 2⁻¹ * ((∫⁻ t in Ioi 0, X V t) * (∫⁻ t in Ioi 0, Y V t)) := by rw [LX, LY]
    _ ≤ 2⁻¹ * ((∫⁻ t in Ioo 0 1, X V t) * (∫⁻ t in Ioo 0 1, Y V t)) := by
        gcongr 2⁻¹ * (?_ * ?_)
        · exact cut_to_unit _ fun t ht => X_eq_zero h ht
        · exact cut_to_unit _ fun t ht => Y_eq_zero h ht
    _ ≤ 2⁻¹ * ∫⁻ t in Ioo 0 1, X V t * Y V t := by
        gcongr 2⁻¹ * ?_
        exact chebyshev_antitone _ X_antitone Y_antitone
    _ = ∫⁻ t in Ioo 0 1, 2⁻¹ * (X V t * Y V t) :=
        (lintegral_const_mul _ (X_antitone.measurable.mul Y_antitone.measurable)).symm
    _ ≤ ∫⁻ t in Ioo 0 1, volume ({p | t < V p} ∩ T) :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
          (tri_bound h ht.2).trans (measure_mono (inter_subset_inter_left _ fun p hp => hp.2)))
    _ ≤ ∫⁻ t in Ioi 0, volume ({p | t < V p} ∩ T) := lintegral_mono_set Ioo_subset_Ioi_self
    _ = ∫⁻ p in T, ENNReal.ofReal (V p) := LT.symm

end CP
