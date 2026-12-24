module

public import BL.Fish
public import CP.Main

/-!
# Uniform linear extensions as words, and the contraction inequality
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL

open CP Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- Linear extensions of the subposet on `D`, listed as words `w 0, w 1, …`. -/
noncomputable def LX (m : ℕ) (D : Finset α) : Finset (Fin m → α) :=
  Finset.univ.filter fun w => Function.Injective w ∧ Finset.univ.image w = D ∧
    ∀ a b, w a < w b → a < b

lemma mem_LX {m : ℕ} {D : Finset α} {w : Fin m → α} :
    w ∈ LX m D ↔ Function.Injective w ∧ Finset.univ.image w = D ∧ ∀ a b, w a < w b → a < b := by
  simp [LX]

/-- A word as a bijection from positions to elements. -/
noncomputable def eqv {m : ℕ} {D : Finset α} (w : Fin m → α) (h : w ∈ LX m D) : Fin m ≃ D :=
  Equiv.ofBijective
    (fun a => (⟨w a, (mem_LX.1 h).2.1.subset (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩ : D))
    ⟨fun _ _ hab => (mem_LX.1 h).1 (congrArg Subtype.val hab), fun ⟨x, hx⟩ => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 ((mem_LX.1 h).2.1.symm.subset hx)
      exact ⟨a, Subtype.ext ha⟩⟩

lemma eqv_apply {m : ℕ} {D : Finset α} (w : Fin m → α) (h : w ∈ LX m D) (a : Fin m) :
    (eqv w h a : α) = w a := rfl

lemma eqv_symm {m : ℕ} {D : Finset α} (w : Fin m → α) (h : w ∈ LX m D) (x : D) :
    w ((eqv w h).symm x) = x := by
  rw [← eqv_apply w h, Equiv.apply_symm_apply]

lemma card_LX (D : Finset α) {m : ℕ} (hm : D.card = m) :
    ((LX m D).card : ℝ) = m.factorial * vo D := by
  subst hm
  have h := stanleyVolume_holds (α := α) D
  have h1 : numLE D = (LX D.card D).card := by
    unfold numLE
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    refine
      { toFun := fun g => ⟨fun a => (g.1.symm a : α), mem_LX.2 ⟨fun a b h => ?_, ?_, fun a b h => ?_⟩⟩
        invFun := fun w => ⟨(eqv w.1 w.2).symm, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · exact g.1.symm.injective (Subtype.ext h)
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ (g.1.symm a).2, fun hx => ⟨g.1 ⟨x, hx⟩, by simp⟩⟩
    · have := g.2 (g.1.symm a) (g.1.symm b) h
      simpa using this
    · intro i j hij
      refine (mem_LX.1 w.2).2.2 _ _ ?_
      rw [eqv_symm w.1 w.2, eqv_symm w.1 w.2]
      exact hij
    · intro g
      apply Subtype.ext
      apply Equiv.symm_bijective.injective
      ext a
      rfl
    · intro w
      apply Subtype.ext
      funext a
      rfl
  rw [vol_eq, h1] at h
  have h2 := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (vo_pos D).le] using h2

/-- Words in `LX (k+l) D` with given first `k` letters. -/
noncomputable def pre (k l : ℕ) (D : Finset α) (u : Fin k → α) : Finset (Fin (k + l) → α) :=
  (LX (k + l) D).filter fun w => (fun a => w (Fin.castAdd l a)) = u

lemma pre_le {k l : ℕ} {I : Finset α} {u : Fin k → α} (h : (pre k l I u).Nonempty) :
    (Function.Injective u ∧ (∀ a b, u a < u b → a < b) ∧ Finset.univ.image u ⊆ I ∧
      ∀ x ∈ Finset.univ.image u, ∀ y ∈ I, y ≤ x → y ∈ Finset.univ.image u) ∧
    (pre k l I u).card ≤ (LX l (I \ Finset.univ.image u)).card := by
  constructor
  · obtain ⟨w, hw⟩ := h
    obtain ⟨hw', rfl⟩ := Finset.mem_filter.1 hw
    obtain ⟨h1, h2, h3⟩ := mem_LX.1 hw'
    refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun x hx => ?_, fun x hx y hy hyx => ?_⟩
    · exact Fin.castAdd_injective k l (h1 hab)
    · have := Fin.lt_def.1 (h3 _ _ hab)
      exact Fin.lt_def.2 (by simpa only [Fin.val_castAdd] using this)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← h2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← h2] at hy
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
      have hb : (b : ℕ) ≤ a := by
        rcases hyx.lt_or_eq with hlt | he
        · have := h3 _ _ hlt
          simp only [Fin.lt_def, Fin.val_castAdd] at this
          omega
        · rw [h1 he]; simp
      exact Finset.mem_image.2 ⟨⟨b, hb.trans_lt a.2⟩, Finset.mem_univ _, by congr 1⟩
  · refine Finset.card_le_card_of_injOn (fun w a => w (Fin.natAdd k a)) ?_ ?_
    · intro w hw
      obtain ⟨hw', hu⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      obtain ⟨h1, h2, h3⟩ := mem_LX.1 hw'
      have hu' : ∀ b, u b = w (Fin.castAdd l b) := fun b => (congrFun hu b).symm
      refine Finset.mem_coe.2 (mem_LX.2 ⟨fun a b hab => ?_, ?_, fun a b hab => ?_⟩)
      · exact Fin.natAdd_injective l k (h1 hab)
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, ← h2]
        constructor
        · rintro ⟨a, rfl⟩
          refine ⟨⟨_, rfl⟩, ?_⟩
          rintro ⟨b, hb⟩
          rw [hu' b] at hb
          have := congrArg Fin.val (h1 hb)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          have := b.2
          omega
        · rintro ⟨⟨a, rfl⟩, hn⟩
          induction a using Fin.addCases with
          | left i => exact absurd ⟨i, hu' i⟩ hn
          | right i => exact ⟨i, rfl⟩
      · have := Fin.lt_def.1 (h3 _ _ hab)
        simp only [Fin.val_natAdd] at this
        exact Fin.lt_def.2 (by omega)
    · intro w hw w' hw' he
      obtain ⟨_, h1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      obtain ⟨_, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
      funext a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · exact congrFun (h1.trans h2.symm) i
      · exact congrFun he i

lemma le_pre {k l : ℕ} {D : Finset α} {u : Fin k → α} (hu : Function.Injective u)
    (hu2 : ∀ a b, u a < u b → a < b) (hUD : Finset.univ.image u ⊆ D)
    (hU : ∀ x ∈ Finset.univ.image u, ∀ y ∈ D, y ≤ x → y ∈ Finset.univ.image u) :
    (LX l (D \ Finset.univ.image u)).card ≤ (pre k l D u).card := by
  refine Finset.card_le_card_of_injOn (fun w => Fin.append u w) ?_ ?_
  · intro w hw
    obtain ⟨h1, h2, h3⟩ := mem_LX.1 (Finset.mem_coe.1 hw)
    have hn : ∀ i, w i ∈ D \ Finset.univ.image u := fun i => by
      rw [← h2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hm : ∀ i, u i ∈ Finset.univ.image u := fun i =>
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_LX.2 ⟨?_, ?_, ?_⟩, by funext a; simp⟩)
    · intro a b
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) b
      · simp only [Fin.append_left]; intro h; rw [hu h]
      · simp only [Fin.append_left, Fin.append_right]
        intro h; exact absurd (h ▸ hm i) (Finset.mem_sdiff.1 (hn j)).2
      · simp only [Fin.append_left, Fin.append_right]
        intro h; exact absurd (h.symm ▸ hm j) (Finset.mem_sdiff.1 (hn i)).2
      · simp only [Fin.append_right]; intro h; rw [h1 h]
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) a
        · simpa using hUD (hm i)
        · simpa using (Finset.mem_sdiff.1 (hn i)).1
      · intro hx
        by_cases hxu : x ∈ Finset.univ.image u
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxu
          exact ⟨Fin.castAdd l a, by simp⟩
        · have : x ∈ D \ Finset.univ.image u := Finset.mem_sdiff.2 ⟨hx, hxu⟩
          rw [← h2] at this
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 this
          exact ⟨Fin.natAdd k a, by simp⟩
    · intro a b
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) b
      · simp only [Fin.append_left]; intro h
        have := Fin.lt_def.1 (hu2 _ _ h)
        exact Fin.lt_def.2 (by simpa only [Fin.val_castAdd] using this)
      · intro _
        have := i.2
        exact Fin.lt_def.2 (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
      · simp only [Fin.append_left, Fin.append_right]
        intro h
        exact absurd (hU _ (hm j) _ (Finset.mem_sdiff.1 (hn i)).1 h.le) (Finset.mem_sdiff.1 (hn i)).2
      · simp only [Fin.append_right]; intro h
        have := Fin.lt_def.1 (h3 _ _ h)
        exact Fin.lt_def.2 (by simp only [Fin.val_natAdd]; omega)
  · intro w _ w' _ he
    funext a
    have := congrFun he (Fin.natAdd k a)
    simpa using this

/-- Mean of a function of the first `k` letters over the linear extensions of `D`. -/
noncomputable def mean (k l : ℕ) (Φ : (Fin k → α) → ℝ) (D : Finset α) : ℝ :=
  (∑ w ∈ LX (k + l) D, Φ fun a => w (Fin.castAdd l a)) / (LX (k + l) D).card

lemma mean_eq (k l : ℕ) (Φ : (Fin k → α) → ℝ) (D : Finset α) :
    mean k l Φ D = ∑ u, ((pre k l D u).card : ℝ) / (LX (k + l) D).card * Φ u := by
  unfold mean
  rw [← Finset.sum_fiberwise (LX (k + l) D) (fun w => fun a => w (Fin.castAdd l a)), Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Φ u) fun w hw => by rw [(Finset.mem_filter.1 hw).2]]
  rw [Finset.sum_const, nsmul_eq_mul, pre]; ring

lemma card_LX_pos {D : Finset α} {m : ℕ} (hm : D.card = m) : (0 : ℝ) < (LX m D).card := by
  rw [card_LX D hm]; exact mul_pos (by exact_mod_cast m.factorial_pos) (vo_pos D)

/-- The contraction constant `(|I|)_k / (|D|)_k`. -/
noncomputable def rho (k l l' : ℕ) : ℝ :=
  ((k + l').factorial * l.factorial : ℝ) / ((k + l).factorial * l'.factorial)

lemma contr_pt {k l l' : ℕ} {D I : Finset α} (hD : D.card = k + l) (hI' : I.card = k + l')
    (hID : I ⊆ D) (hI : ∀ x ∈ I, ∀ y ∈ D, y ≤ x → y ∈ I) (u : Fin k → α) :
    rho k l l' * (((pre k l' I u).card : ℝ) / (LX (k + l') I).card)
      ≤ ((pre k l D u).card : ℝ) / (LX (k + l) D).card := by
  rcases (pre k l' I u).eq_empty_or_nonempty with h | h
  · rw [h]; simp; positivity
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := pre_le h
  set U := Finset.univ.image u
  have hUD : U ⊆ D := h3.trans hID
  have h4' : ∀ x ∈ U, ∀ y ∈ D, y ≤ x → y ∈ U := fun x hx y hy hyx =>
    h4 x hx y (hI x (h3 hx) y hy hyx) hyx
  have h6 := le_pre (l := l) h1 h2 hUD h4'
  have hUc : U.card = k := by
    rw [Finset.card_image_of_injective _ h1, Finset.card_univ, Fintype.card_fin]
  have c1 : (I \ U).card = l' := by have := Finset.card_sdiff_add_card_eq_card h3; omega
  have c2 : (D \ U).card = l := by have := Finset.card_sdiff_add_card_eq_card hUD; omega
  have h5' : ((pre k l' I u).card : ℝ) ≤ l'.factorial * vo (I \ U) := by
    rw [← card_LX _ c1]; exact_mod_cast h5
  have h6' : (l.factorial : ℝ) * vo (D \ U) ≤ (pre k l D u).card := by
    rw [← card_LX _ c2]; exact_mod_cast h6
  have hv := vo_ideal hID h3 hI h4
  rw [card_LX I hI', card_LX D hD]
  have p1 := vo_pos D
  have p2 := vo_pos I
  have f1 : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have f2 : (0 : ℝ) < l'.factorial := by exact_mod_cast l'.factorial_pos
  have f3 : (0 : ℝ) < (k + l).factorial := by exact_mod_cast (k + l).factorial_pos
  have f4 : (0 : ℝ) < (k + l').factorial := by exact_mod_cast (k + l').factorial_pos
  calc rho k l l' * (((pre k l' I u).card : ℝ) / ((k + l').factorial * vo I))
      ≤ rho k l l' * ((l'.factorial * vo (I \ U)) / ((k + l').factorial * vo I)) := by
        unfold rho; gcongr
    _ = (l.factorial / (k + l).factorial) * (vo (I \ U) / vo I) := by
        unfold rho; field_simp
    _ ≤ (l.factorial / (k + l).factorial) * (vo (D \ U) / vo D) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ p2 p1]; linarith
    _ = (l.factorial * vo (D \ U)) / ((k + l).factorial * vo D) := by field_simp
    _ ≤ _ := by gcongr

lemma sum_pre {k l : ℕ} {D : Finset α} (hD : D.card = k + l) :
    ∑ u, ((pre k l D u).card : ℝ) / (LX (k + l) D).card = 1 := by
  have h := mean_eq k l (fun _ => 1) D
  simp only [mul_one] at h
  rw [← h, mean]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (card_LX_pos hD).ne'

/-- **Contraction**: two nested ideals have close laws of the first `k` letters. -/
theorem contr {k l l' : ℕ} {D I : Finset α} (hD : D.card = k + l) (hI' : I.card = k + l')
    (hID : I ⊆ D) (hI : ∀ x ∈ I, ∀ y ∈ D, y ≤ x → y ∈ I) (Φ : (Fin k → α) → ℝ) {C : ℝ}
    (hΦ : ∀ u, |Φ u| ≤ C) :
    |mean k l Φ D - mean k l' Φ I| ≤ 2 * C * (1 - rho k l l') := by
  set p := fun u => ((pre k l D u).card : ℝ) / (LX (k + l) D).card
  set q := fun u => ((pre k l' I u).card : ℝ) / (LX (k + l') I).card
  set r := rho k l l'
  have hp : ∑ u, p u = 1 := sum_pre hD
  have hq : ∑ u, q u = 1 := sum_pre hI'
  have hpq : ∀ u, r * q u ≤ p u := fun u => contr_pt hD hI' hID hI u
  have hq0 : ∀ u, 0 ≤ q u := fun u => by positivity
  have hr1 : r ≤ 1 := by
    have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpq u
    rwa [← Finset.mul_sum, hp, hq, mul_one] at this
  have e : mean k l Φ D - mean k l' Φ I = ∑ u, (p u - r * q u) * Φ u - (1 - r) * ∑ u, q u * Φ u := by
    rw [mean_eq, mean_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by simp only [p, q]; ring
  have a1 : |∑ u, (p u - r * q u) * Φ u| ≤ (1 - r) * C := by
    calc _ ≤ ∑ u, |(p u - r * q u) * Φ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, (p u - r * q u) * C := Finset.sum_le_sum fun u _ => by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hpq u))]
          exact mul_le_mul_of_nonneg_left (hΦ u) (sub_nonneg.2 (hpq u))
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hq, mul_one]
  have a2 : |∑ u, q u * Φ u| ≤ C := by
    calc _ ≤ ∑ u, |q u * Φ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, q u * C := Finset.sum_le_sum fun u _ => by
          rw [abs_mul, abs_of_nonneg (hq0 u)]
          exact mul_le_mul_of_nonneg_left (hΦ u) (hq0 u)
      _ = _ := by rw [← Finset.sum_mul, hq, one_mul]
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr1)]
  have := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hr1)
  linarith

end BL
