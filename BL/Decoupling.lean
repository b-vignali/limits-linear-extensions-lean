module

public import BL.Words

/-!
# Uniform decoupling (finite posets)

Reveal a uniform linear extension from the end: the mean of a function of the first `k` letters is
a martingale with increments at most `k/m`.
-/

@[expose] public section

open Finset

namespace BL

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- The set of the first `j` letters of a word. -/
noncomputable def pref {j r : ℕ} (w : Fin (j + r) → α) : Finset α :=
  Finset.univ.image fun a : Fin j => w (Fin.castAdd r a)

/-- Maximal elements of `D`. -/
noncomputable def maxs (D : Finset α) : Finset α := D.filter fun z => ∀ x ∈ D, ¬ z < x

lemma snoc_mem {m : ℕ} {D : Finset α} {z : α} (hz : z ∈ maxs D) {v : Fin m → α}
    (hv : v ∈ LX m (D.erase z)) : (Fin.snoc v z : Fin (m + 1) → α) ∈ LX (m + 1) D := by
  obtain ⟨hzD, hzm⟩ := Finset.mem_filter.1 hz
  obtain ⟨h1, h2, h3⟩ := mem_LX.1 hv
  have hvD : ∀ a, v a ∈ D.erase z := fun a => h2.subset (mem_image_of_mem _ (mem_univ a))
  refine mem_LX.2 ⟨?_, ?_, ?_⟩
  · intro a b
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
    · simp
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      intro h; exact absurd h.symm (ne_of_mem_erase (hvD j))
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      intro h; exact absurd h (ne_of_mem_erase (hvD i))
    · simp only [Fin.snoc_castSucc]
      intro h; rw [h1 h]
  · ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simpa using hzD
      · simpa using mem_of_mem_erase (hvD i)
    · intro hx
      by_cases hxz : x = z
      · exact ⟨Fin.last m, by simp [hxz]⟩
      · have : x ∈ D.erase z := mem_erase.2 ⟨hxz, hx⟩
        rw [← h2] at this
        obtain ⟨a, -, rfl⟩ := mem_image.1 this
        exact ⟨a.castSucc, by simp⟩
  · intro a b
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
    · simp
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      intro h; exact absurd h (hzm _ (mem_of_mem_erase (hvD j)))
    · intro _; exact Fin.castSucc_lt_last i
    · simp only [Fin.snoc_castSucc]
      intro h; exact Fin.castSucc_lt_castSucc_iff.2 (h3 _ _ h)

lemma init_mem {m : ℕ} {D : Finset α} {w : Fin (m + 1) → α} (hw : w ∈ LX (m + 1) D) :
    w (Fin.last m) ∈ maxs D ∧ (Fin.init w : Fin m → α) ∈ LX m (D.erase (w (Fin.last m))) := by
  obtain ⟨h1, h2, h3⟩ := mem_LX.1 hw
  have hwD : ∀ a, w a ∈ D := fun a => h2.subset (mem_image_of_mem _ (mem_univ a))
  refine ⟨mem_filter.2 ⟨hwD _, fun x hx hlt => ?_⟩, mem_LX.2 ⟨?_, ?_, ?_⟩⟩
  · rw [← h2] at hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact absurd (h3 _ _ hlt) (not_lt.2 (Fin.le_last a))
  · intro a b h
    exact Fin.castSucc_injective m (h1 h)
  · ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ← h2]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun h => (Fin.castSucc_lt_last a).ne (h1 h), ⟨_, rfl⟩⟩
    · rintro ⟨hn, a, rfl⟩
      induction a using Fin.lastCases with
      | last => exact absurd rfl hn
      | cast i => exact ⟨i, rfl⟩
  · intro a b h
    exact Fin.castSucc_lt_castSucc_iff.1 (h3 _ _ h)

/-- Split a sum over linear extensions according to the last element. -/
lemma sum_last {m : ℕ} (D : Finset α) (F : (Fin (m + 1) → α) → ℝ) :
    ∑ w ∈ LX (m + 1) D, F w = ∑ z ∈ maxs D, ∑ v ∈ LX m (D.erase z), F (Fin.snoc v z) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun w _ => ⟨w (Fin.last m), Fin.init w⟩) (fun p _ => Fin.snoc p.2 p.1)
    (fun w hw => mem_sigma.2 (init_mem hw)) (fun p hp => ?_) (fun w _ => ?_) (fun p _ => ?_)
    (fun w _ => ?_)
  · exact snoc_mem (mem_sigma.1 hp).1 (mem_sigma.1 hp).2
  · exact Fin.snoc_init_self w
  · simp
  · simp

/-- **Lemma 3.1** in averaged form: removing a maximal element changes the mean of a
`[0,1]`-valued function of the first `k` letters by at most `k/m`. -/
lemma step01 {k l : ℕ} {D : Finset α} (hD : D.card = k + (l + 1)) {z : α} (hz : z ∈ maxs D)
    (Φ : (Fin k → α) → ℝ) (h0 : ∀ u, 0 ≤ Φ u) (h1 : ∀ u, Φ u ≤ 1) :
    |mean k l Φ (D.erase z) - mean k (l + 1) Φ D| ≤ k / (k + (l + 1) : ℕ) := by
  obtain ⟨hzD, hzm⟩ := Finset.mem_filter.1 hz
  have hI' : (D.erase z).card = k + l := by rw [card_erase_of_mem hzD, hD]; omega
  have hI : ∀ x ∈ D.erase z, ∀ y ∈ D, y ≤ x → y ∈ D.erase z := by
    intro x hx y hy hyx
    refine mem_erase.2 ⟨?_, hy⟩
    rintro rfl
    rcases hyx.lt_or_eq with h | h
    · exact hzm _ (mem_of_mem_erase hx) h
    · exact ne_of_mem_erase hx h.symm
  set p := fun u => ((pre k (l + 1) D u).card : ℝ) / (LX (k + (l + 1)) D).card
  set q := fun u => ((pre k l (D.erase z) u).card : ℝ) / (LX (k + l) (D.erase z)).card
  have hr : rho k (l + 1) l = 1 - k / (k + (l + 1) : ℕ) := by
    unfold rho
    have e1 : (((k + (l + 1)).factorial : ℕ) : ℝ) = (k + (l + 1) : ℕ) * ((k + l).factorial : ℕ) := by
      rw [show k + (l + 1) = (k + l) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    have e2 : (((l + 1).factorial : ℕ) : ℝ) = (l + 1 : ℕ) * (l.factorial : ℕ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f2 : ((l.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
    have f4 : (((k + l).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (k + l).factorial_ne_zero
    have f5 : ((k + (l + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [e1, e2]
    field_simp
    push_cast; ring
  set r := rho k (l + 1) l
  have hp : ∑ u, p u = 1 := sum_pre hD
  have hq : ∑ u, q u = 1 := sum_pre hI'
  have hpq : ∀ u, r * q u ≤ p u := fun u => contr_pt hD hI' (erase_subset _ _) hI u
  have hq0 : ∀ u, 0 ≤ q u := fun u => by positivity
  have hr1 : 0 ≤ 1 - r := by rw [hr]; simp only [sub_sub_cancel]; positivity
  have e : mean k (l + 1) Φ D - mean k l Φ (D.erase z)
      = ∑ u, (p u - r * q u) * Φ u - (1 - r) * ∑ u, q u * Φ u := by
    rw [mean_eq, mean_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by simp only [p, q]; ring
  have a0 : 0 ≤ ∑ u, (p u - r * q u) * Φ u :=
    Finset.sum_nonneg fun u _ => mul_nonneg (sub_nonneg.2 (hpq u)) (h0 u)
  have a1 : ∑ u, (p u - r * q u) * Φ u ≤ 1 - r := by
    calc _ ≤ ∑ u, (p u - r * q u) * 1 := Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (h1 u) (sub_nonneg.2 (hpq u))
      _ = _ := by simp only [mul_one]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hq, mul_one]
  have b0 : 0 ≤ ∑ u, q u * Φ u := Finset.sum_nonneg fun u _ => mul_nonneg (hq0 u) (h0 u)
  have b1 : ∑ u, q u * Φ u ≤ 1 := by
    calc _ ≤ ∑ u, q u * 1 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h1 u) (hq0 u)
      _ = _ := by simp only [mul_one]; exact hq
  have c1 := mul_le_mul_of_nonneg_left b1 hr1
  have c0 := mul_nonneg hr1 b0
  have hr' : (k : ℝ) / (k + (l + 1) : ℕ) = 1 - r := by rw [hr]; ring
  rw [hr', abs_sub_comm, e, abs_le]
  constructor <;> linarith

lemma mean_mul {k l : ℕ} (Φ : (Fin k → α) → ℝ) {D : Finset α} (hD : D.card = k + l) :
    ((LX (k + l) D).card : ℝ) * mean k l Φ D = ∑ w ∈ LX (k + l) D, Φ fun a => w (Fin.castAdd l a) := by
  unfold mean; rw [mul_div_cancel₀ _ (card_LX_pos hD).ne']

omit [Fintype α] [PartialOrder α] in
lemma pref_snoc {j r : ℕ} (v : Fin (j + r) → α) (z : α) :
    pref (j := j) (r := r + 1) (Fin.snoc v z : Fin (j + r + 1) → α) = pref v := by
  unfold pref
  congr 1
  funext a
  exact Fin.snoc_castSucc (α := fun _ => α) z v (Fin.castAdd r a)

lemma pref_zero {j : ℕ} {D : Finset α} {w : Fin (j + 0) → α} (hw : w ∈ LX (j + 0) D) :
    pref (j := j) (r := 0) w = D := (mem_LX.1 hw).2.1

/-- The conditional means average to the mean, and their variance is at most
`k² (1/j - 1/N)`, with `j = k + l` and `N = k + l + r`. -/
theorem decoupling_words {k l : ℕ} (hj : 0 < k + l) (Φ : (Fin k → α) → ℝ) (h0 : ∀ u, 0 ≤ Φ u)
    (h1 : ∀ u, Φ u ≤ 1) (r : ℕ) : ∀ D : Finset α, D.card = k + l + r →
    ∑ w ∈ LX (k + l + r) D, mean k l Φ (pref w) = (LX (k + l + r) D).card * mean k (l + r) Φ D ∧
    ∑ w ∈ LX (k + l + r) D, (mean k l Φ (pref w) - mean k (l + r) Φ D) ^ 2
      ≤ (LX (k + l + r) D).card * ((k : ℝ) ^ 2 * (1 / (k + l : ℕ) - 1 / (k + l + r : ℕ))) := by
  induction r with
  | zero =>
    intro D _
    constructor
    · rw [Finset.sum_congr rfl fun w hw => by rw [pref_zero hw], Finset.sum_const, nsmul_eq_mul]; rfl
    · rw [Finset.sum_congr rfl fun w hw => by rw [pref_zero hw]]
      simp
  | succ r ih =>
    intro D hD
    have hD' : D.card = k + (l + r + 1) := by omega
    set M := mean k (l + (r + 1)) Φ D
    have hz : ∀ z ∈ maxs D, (D.erase z).card = k + l + r := fun z hz => by
      rw [card_erase_of_mem (mem_filter.1 hz).1, hD]; omega
    have sl : ∀ F : (Fin (k + l + (r + 1)) → α) → ℝ, ∑ w ∈ LX (k + l + (r + 1)) D, F w =
        ∑ z ∈ maxs D, ∑ v ∈ LX (k + l + r) (D.erase z),
          F (Fin.snoc v z : Fin (k + l + r + 1) → α) := fun F => sum_last (m := k + l + r) D F
    have hcard : ((LX (k + l + (r + 1)) D).card : ℝ) =
        ∑ z ∈ maxs D, ((LX (k + l + r) (D.erase z)).card : ℝ) := by
      have := sl fun _ => 1
      simpa using this
    have hM : ((LX (k + l + (r + 1)) D).card : ℝ) * M =
        ∑ z ∈ maxs D, ((LX (k + l + r) (D.erase z)).card : ℝ) * mean k (l + r) Φ (D.erase z) := by
      have e := mean_mul (l := l + r + 1) Φ hD'
      have e2 := sum_last (m := k + (l + r)) D fun w => Φ fun a => w (Fin.castAdd (l + r + 1) a)
      have e3 : ∀ z ∈ maxs D, ∑ v ∈ LX (k + (l + r)) (D.erase z),
          Φ (fun a => (Fin.snoc v z : Fin (k + (l + r) + 1) → α) (Fin.castAdd (l + r + 1) a)) =
          ((LX (k + (l + r)) (D.erase z)).card : ℝ) * mean k (l + r) Φ (D.erase z) := by
        intro z hz'
        rw [mean_mul Φ (by rw [hz z hz']; omega)]
        refine Finset.sum_congr rfl fun v _ => congrArg Φ (funext fun a => ?_)
        exact Fin.snoc_castSucc (α := fun _ => α) z v (Fin.castAdd (l + r) a)
      have e4 := e.trans (e2.trans (Finset.sum_congr rfl e3))
      have a1 : k + l + r = k + (l + r) := by omega
      have a2 : k + l + (r + 1) = k + (l + r + 1) := by omega
      rw [a1, a2]; exact e4
    constructor
    · rw [hM, sl]
      refine Finset.sum_congr rfl fun z hz' => ?_
      rw [← (ih _ (hz z hz')).1]
      exact Finset.sum_congr rfl fun v _ => by rw [pref_snoc]
    · rw [sl, hcard, Finset.sum_mul]
      refine Finset.sum_le_sum fun z hz' => ?_
      obtain ⟨i1, i2⟩ := ih _ (hz z hz')
      set c := ((LX (k + l + r) (D.erase z)).card : ℝ)
      set m := mean k (l + r) Φ (D.erase z)
      have hstep : |m - M| ≤ k / (k + (l + r + 1) : ℕ) := step01 (l := l + r) hD' hz' Φ h0 h1
      have e1 : ∑ v ∈ LX (k + l + r) (D.erase z),
          (mean k l Φ (pref (j := k + l) (r := r + 1) (Fin.snoc v z : Fin (k + l + r + 1) → α)) - M) ^ 2 =
          ∑ v ∈ LX (k + l + r) (D.erase z), (mean k l Φ (pref v) - m) ^ 2 + c * (m - M) ^ 2 := by
        have : ∀ v : Fin (k + l + r) → α,
            (mean k l Φ (pref (j := k + l) (r := r + 1) (Fin.snoc v z : Fin (k + l + r + 1) → α)) - M) ^ 2 =
            (mean k l Φ (pref v) - m) ^ 2 + (2 * (m - M) * mean k l Φ (pref v)
              + (- 2 * m * (m - M) + (m - M) ^ 2)) := by
          intro v; rw [pref_snoc]; ring
        simp only [this]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, i1, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [e1]
      have hc : 0 ≤ c := Nat.cast_nonneg _
      have hsq : (m - M) ^ 2 ≤ (k / (k + (l + r + 1) : ℕ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hstep 2
      have hnum : ((k : ℝ) ^ 2 * (1 / (k + l : ℕ) - 1 / (k + l + r : ℕ))) +
          (k / (k + (l + r + 1) : ℕ)) ^ 2 ≤
          (k : ℝ) ^ 2 * (1 / (k + l : ℕ) - 1 / (k + l + (r + 1) : ℕ)) := by
        have hn : (0 : ℝ) < (k + l + r : ℕ) := by exact_mod_cast (by omega : 0 < k + l + r)
        have e : ((k + (l + r + 1) : ℕ) : ℝ) = (k + l + r : ℕ) + 1 := by push_cast; ring
        have e' : ((k + l + (r + 1) : ℕ) : ℝ) = (k + l + r : ℕ) + 1 := by push_cast; ring
        rw [e, e']
        set n : ℝ := ((k + l + r : ℕ) : ℝ)
        have : (1 / (n + 1)) ^ 2 ≤ 1 / n - 1 / (n + 1) := by
          rw [div_sub_div _ _ hn.ne' (by positivity), div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have := mul_le_mul_of_nonneg_left this (sq_nonneg (k : ℝ))
        have e3 : ((k : ℝ) / (n + 1)) ^ 2 = (k : ℝ) ^ 2 * (1 / (n + 1)) ^ 2 := by ring
        rw [e3]; linarith
      calc _ ≤ c * ((k : ℝ) ^ 2 * (1 / (k + l : ℕ) - 1 / (k + l + r : ℕ))) +
            c * (k / (k + (l + r + 1) : ℕ)) ^ 2 := by
              gcongr
        _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hnum hc

end BL
