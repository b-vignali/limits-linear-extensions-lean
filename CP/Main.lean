module

public import Mathlib
public import CP.Volume
public import CP.Stanley

/-!
# Chan–Pak Conjecture 8.1

For `x` minimal, `y` maximal, `x ≠ y`, `n = |P|`:
`n / (2 (n-1)) · e(P-x) · e(P-y) ≤ e(P) · e(P-x-y)`.
This file proves it from two classical theorems stated as hypotheses:
* the multiplicative Brunn–Minkowski inequality for nonempty compact sets (`BrunnMinkowskiMul`);
* Stanley's formula `e(P) = |P|! · vol O(P)` for the order polytope (`StanleyVolume`).
This archive contains the proof of the second one, `stanleyVolume_holds` below (from `CP/Stanley.lean`),
which is the only result of this file used in `BL/`. The first one is proved in the original
formalization, doi:10.5281/zenodo.25254162, and is not needed here.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Pointwise

set_option linter.unusedSectionVars false

universe u

namespace CP

/-- Multiplicative (dimension-free) Brunn–Minkowski inequality, for nonempty compact sets
(e.g. Gardner, Bull. AMS 39 (2002), eq. (11)). Not in Mathlib; used as a hypothesis. -/
def BrunnMinkowskiMul : Prop :=
  ∀ (ι : Type u) [Fintype ι] (A B : Set (ι → ℝ)), IsCompact A → IsCompact B →
    A.Nonempty → B.Nonempty → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      volume A ^ (1 - θ) * volume B ^ θ ≤ volume ((1 - θ) • A + θ • B)

lemma min_le_geom {x y : ℝ≥0∞} (hx : x ≠ ⊤) (_hy : y ≠ ⊤) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min x y ≤ x ^ (1 - θ) * y ^ θ := by
  set m := min x y
  rcases eq_or_ne m 0 with hm | hm
  · rw [hm]; exact zero_le
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top hx (min_le_left _ _)
  calc m = m ^ (1 - θ) * m ^ θ := by
        rw [← ENNReal.rpow_add _ _ hm hmt]; simp
    _ ≤ x ^ (1 - θ) * y ^ θ := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _

variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]

lemma Vt_le (xm ym : α) (p : ℝ × ℝ) : Vt xm ym p ≤ volume (OPs (sQ xm ym)) :=
  measure_mono (Kp_subset xm ym p)

lemma Vt_ne_top (xm ym : α) (p : ℝ × ℝ) : Vt xm ym p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((Vt_le xm ym p).trans (volume_OPs_le_one _))

/-- `Ṽ` is midpoint-quasi-concave: `min(Ṽ p, Ṽ p') ≤ Ṽ(θ p + θ' p')`. -/
lemma Vt_quasiconcave (hBM : BrunnMinkowskiMul.{u}) (xm ym : α) (p p' : ℝ × ℝ) {θ θ' : ℝ}
    (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (hs : θ + θ' = 1) :
    min (Vt xm ym p) (Vt xm ym p') ≤ Vt xm ym (θ • p + θ' • p') := by
  rcases (Kp xm ym p).eq_empty_or_nonempty with he | hne
  · simp [Vt, he]
  rcases (Kp xm ym p').eq_empty_or_nonempty with he' | hne'
  · simp [Vt, he']
  have h1 : θ = 1 - θ' := by linarith
  have hBM' := hBM (sQ xm ym) (Kp xm ym p) (Kp xm ym p') (isCompact_Kp _ _ _) (isCompact_Kp _ _ _)
    hne hne' θ' hθ' (by linarith)
  rw [← h1] at hBM'
  calc min (Vt xm ym p) (Vt xm ym p')
      ≤ Vt xm ym p ^ (1 - θ') * Vt xm ym p' ^ θ' :=
        min_le_geom (Vt_ne_top _ _ _) (Vt_ne_top _ _ _) hθ' (by linarith)
    _ = volume (Kp xm ym p) ^ θ * volume (Kp xm ym p') ^ θ' := by rw [← h1]; rfl
    _ ≤ volume (θ • Kp xm ym p + θ' • Kp xm ym p') := hBM'
    _ ≤ Vt xm ym (θ • p + θ' • p') := measure_mono (Kp_combo xm ym p p' hθ hθ' hs)

lemma conv_superlevel (hBM : BrunnMinkowskiMul.{u}) (xm ym : α) (m : ℝ≥0∞) (hm0 : m ≠ 0)
    (τ : ℝ) : Convex ℝ {p : ℝ × ℝ | p ∈ sq ∧ τ < (Vt xm ym p / m).toReal} := by
  intro p hp p' hp' θ θ' hθ hθ' hs
  refine ⟨(convex_Icc (0:ℝ) 1).prod (convex_Icc (0:ℝ) 1) hp.1 hp'.1 hθ hθ' hs, ?_⟩
  have hfin : ∀ q, Vt xm ym q / m ≠ ⊤ := fun q => (ENNReal.div_lt_top (Vt_ne_top _ _ _) hm0).ne
  have hq := Vt_quasiconcave hBM xm ym p p' hθ hθ' hs
  rcases le_total (Vt xm ym p) (Vt xm ym p') with h | h
  · rw [min_eq_left h] at hq
    exact hp.2.trans_le (ENNReal.toReal_mono (hfin _) (ENNReal.div_le_div_right hq m))
  · rw [min_eq_right h] at hq
    exact hp'.2.trans_le (ENNReal.toReal_mono (hfin _) (ENNReal.div_le_div_right hq m))

/-- **Volume form of Chan–Pak 8.1.** -/
theorem volume_form (hBM : BrunnMinkowskiMul.{u}) {xm ym : α} (hxy : xm ≠ ym)
    (hmin : ∀ p : α, ¬ p < xm) (hmax : ∀ p : α, ¬ ym < p) :
    2⁻¹ * (volume (OPs (Finset.univ.erase ym)) * volume (OPs (Finset.univ.erase xm)))
      ≤ volume (OPs (sQ xm ym)) * volume (OPs (Finset.univ : Finset α)) := by
  set m := volume (OPs (sQ xm ym)) with hmdef
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (volume_OPs_le_one _)
  have hFx := fibre_x hxy
  have hFy := fibre_y hxy
  have hFxy := fibre_xy hxy hmin hmax
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hz : ∀ p, Vt xm ym p = 0 := fun p => le_antisymm ((Vt_le xm ym p).trans hm0.le) zero_le
    have : volume (OPs (Finset.univ.erase ym)) = 0 := by
      refine le_antisymm (hFx.trans ?_) zero_le
      simp [hz]
    rw [this]; simp
  -- normalised V
  set V : ℝ × ℝ → ℝ := fun p => (Vt xm ym p / m).toReal with hVdef
  have hfin : ∀ q, Vt xm ym q / m ≠ ⊤ := fun q => (ENNReal.div_lt_top (Vt_ne_top _ _ _) hm0).ne
  have hofR : ∀ q, ENNReal.ofReal (V q) = Vt xm ym q * m⁻¹ := fun q => by
    rw [hVdef, ENNReal.ofReal_toReal (hfin q), div_eq_mul_inv]
  have hK : KeyHyp V := by
    refine ⟨fun p => ENNReal.toReal_nonneg, fun p => ?_, ?_, fun τ => ?_, ?_⟩
    · have : Vt xm ym p / m ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact Vt_le _ _ _)
      exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
    · simp only [hVdef]
      rw [Vt, Kp_zero_one, ← hmdef, ENNReal.div_self hm0 hmt, ENNReal.toReal_one]
    · exact conv_superlevel hBM xm ym m hm0 τ
    · exact ((measurable_Vt xm ym).div_const m).ennreal_toReal
  have hkey := key_lemma hK
  simp_rw [hofR] at hkey
  have mV := measurable_Vt xm ym
  have m1 : Measurable fun a : ℝ => Vt xm ym (a, 1) := mV.comp (measurable_id.prodMk measurable_const)
  have m2 : Measurable fun b : ℝ => Vt xm ym (0, b) := mV.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ m1, lintegral_mul_const _ m2, lintegral_mul_const _ mV] at hkey
  set I1 := ∫⁻ a in Icc (0:ℝ) 1, Vt xm ym (a, 1)
  set I2 := ∫⁻ b in Icc (0:ℝ) 1, Vt xm ym (0, b)
  set I3 := ∫⁻ p in T, Vt xm ym p
  have hmm : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hmt
  have h2 : 2⁻¹ * (I1 * I2) ≤ I3 * m := by
    have := mul_le_mul_left hkey (m * m)
    calc 2⁻¹ * (I1 * I2) = 2⁻¹ * (I1 * I2) * ((m⁻¹ * m) * (m⁻¹ * m)) := by rw [hmm]; ring
      _ = 2⁻¹ * (I1 * m⁻¹ * (I2 * m⁻¹)) * (m * m) := by ring
      _ ≤ I3 * m⁻¹ * (m * m) := this
      _ = I3 * m * (m⁻¹ * m) := by ring
      _ = I3 * m := by rw [hmm, mul_one]
  calc 2⁻¹ * (volume (OPs (Finset.univ.erase ym)) * volume (OPs (Finset.univ.erase xm)))
      ≤ 2⁻¹ * (I1 * I2) := by gcongr
    _ ≤ I3 * m := h2
    _ ≤ volume (OPs (Finset.univ : Finset α)) * m := by gcongr
    _ = m * volume (OPs (Finset.univ : Finset α)) := mul_comm _ _

/-- Linear extensions of the subposet on `s`, as order-compatible bijections onto `Fin |s|`. -/
def LinExt (s : Finset α) : Type u := {g : s ≃ Fin s.card // ∀ i j : s, (i : α) < j → g i < g j}

/-- Number of linear extensions `e(s)` of the subposet on `s`. -/
noncomputable def numLE (s : Finset α) : ℕ := Nat.card (LinExt s)

/-- Stanley's volume formula `e(s) = |s|! · vol O(s)` (Stanley, Discrete Comput. Geom. 1 (1986),
Cor. 4.2), for the subposets of `α`. Not in Mathlib; used as a hypothesis. -/
def StanleyVolume (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α] : Prop :=
  ∀ s : Finset α, (numLE s : ℝ≥0∞) = (s.card.factorial : ℝ≥0∞) * volume (OPs s)

/-- **Chan–Pak Conjecture 8.1** (sharp form), assuming Brunn–Minkowski and Stanley's formula. -/
theorem chan_pak_8_1 (hBM : BrunnMinkowskiMul.{u}) (hSt : StanleyVolume α) {xm ym : α}
    (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm) (hmax : ∀ p : α, ¬ ym < p) :
    (Fintype.card α : ℝ) / (2 * ((Fintype.card α : ℝ) - 1)) *
        ((numLE (Finset.univ.erase xm) : ℝ) * numLE (Finset.univ.erase ym))
      ≤ (numLE (Finset.univ : Finset α) : ℝ) * numLE (sQ xm ym) := by
  have hcx : (Finset.univ.erase xm).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcy : (Finset.univ.erase ym).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcQ : (sQ xm ym).card = Fintype.card α - 2 := by
    unfold sQ
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hxy]), hcx]
    omega
  have hn : 2 ≤ Fintype.card α := by
    have h2 : ({xm, ym} : Finset α).card = 2 := Finset.card_pair hxy
    rw [← h2]; exact Finset.card_le_univ _
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card α = N + 2 := ⟨Fintype.card α - 2, by omega⟩
  have hfin : ∀ s : Finset α, volume (OPs s) ≠ ⊤ :=
    fun s => ne_top_of_le_ne_top ENNReal.one_ne_top (volume_OPs_le_one s)
  have hreal : ∀ s : Finset α,
      (numLE s : ℝ) = (s.card.factorial : ℝ) * (volume (OPs s)).toReal := by
    intro s
    have := congrArg ENNReal.toReal (hSt s)
    rw [ENNReal.toReal_mul] at this
    simpa using this
  have hVr : 2⁻¹ * ((volume (OPs (Finset.univ.erase ym))).toReal *
        (volume (OPs (Finset.univ.erase xm))).toReal)
      ≤ (volume (OPs (sQ xm ym))).toReal * (volume (OPs (Finset.univ : Finset α))).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (hfin _) (hfin _)) (volume_form hBM hxy hmin hmax)
    simpa [ENNReal.toReal_mul] using this
  rw [hreal, hreal, hreal, hreal, hcx, hcy, hcQ, Finset.card_univ, hN]
  set vx := (volume (OPs (Finset.univ.erase xm))).toReal
  set vy := (volume (OPs (Finset.univ.erase ym))).toReal
  set vQ := (volume (OPs (sQ xm ym))).toReal
  set vU := (volume (OPs (Finset.univ : Finset α))).toReal
  have e1 : N + 2 - 1 = N + 1 := by omega
  have e2 : N + 2 - 2 = N := by omega
  rw [e1, e2, Nat.factorial_succ (N + 1), Nat.factorial_succ N]
  push_cast
  set F : ℝ := (N.factorial : ℝ)
  have hF : 0 ≤ F := by positivity
  have key : vy * vx ≤ 2 * (vQ * vU) := by linarith
  have hpos : (0:ℝ) < 2 * ((N:ℝ) + 2 - 1) := by
    have : (0:ℝ) ≤ N := N.cast_nonneg
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have hc : 0 ≤ ((N:ℝ) + 2) * ((N:ℝ) + 1) * ((N:ℝ) + 1) * F * F := by positivity
  calc ((N:ℝ) + 2) * (((N:ℝ) + 1) * F * vx * (((N:ℝ) + 1) * F * vy))
      = (((N:ℝ) + 2) * ((N:ℝ) + 1) * ((N:ℝ) + 1) * F * F) * (vy * vx) := by ring
    _ ≤ (((N:ℝ) + 2) * ((N:ℝ) + 1) * ((N:ℝ) + 1) * F * F) * (2 * (vQ * vU)) :=
        mul_le_mul_of_nonneg_left key hc
    _ = ((N:ℝ) + 1 + 1) * (((N:ℝ) + 1) * F) * vU * (F * vQ) * (2 * ((N:ℝ) + 2 - 1)) := by ring

/-- Stanley's formula holds (formalised in `CP/Stanley.lean`). -/
theorem stanleyVolume_holds : StanleyVolume α := by
  intro s
  exact Stanley.stanley (β := s) (Fintype.card_coe s)

/-- **Chan–Pak Conjecture 8.1**, assuming only the Brunn–Minkowski inequality. -/
theorem chan_pak_8_1' (hBM : BrunnMinkowskiMul.{u}) {xm ym : α}
    (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm) (hmax : ∀ p : α, ¬ ym < p) :
    (Fintype.card α : ℝ) / (2 * ((Fintype.card α : ℝ) - 1)) *
        ((numLE (Finset.univ.erase xm) : ℝ) * numLE (Finset.univ.erase ym))
      ≤ (numLE (Finset.univ : Finset α) : ℝ) * numLE (sQ xm ym) :=
  chan_pak_8_1 hBM stanleyVolume_holds hxy hmin hmax

end CP
