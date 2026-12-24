module

public import BL.Defs
public import BL.Conc

/-!
# From outcomes to finite posets
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL

open CP CP.Stanley Classical

/-- Keep only the first `k` labels and the relations between the first `k` integers. -/
def tr (k : ℕ) (ω : Om) : Om :=
  ⟨(fun i => if i < k then ω.lab i else 0, fun i j => decide (j < k) && ω.rel i j), by
    refine ⟨fun i j h => ω.2.1 i j (by simp only [Bool.and_eq_true] at h; exact h.2), fun i j l h1 h2 => ?_⟩
    simp only [Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨h2.1, ω.2.2 i j l h1.2 h2.2⟩⟩

/-- The outcome read along the word `u`. -/
def wd {k : ℕ} (ω : Om) (u : Fin k → ℕ) : Om :=
  ⟨(fun i => if h : i < k then ω.lab (u ⟨i, h⟩) else 0,
    fun i j => if h : i < j ∧ j < k then ω.rel (u ⟨i, h.1.trans h.2⟩) (u ⟨j, h.2⟩) else false), by
    constructor
    · intro i j h
      by_contra h'
      simp [h'] at h
    · intro i j l h1 h2
      simp only at h1 h2 ⊢
      split_ifs at h1 h2 with a b
      · rw [dite_eq_left ⟨a.1.trans b.1, b.2⟩]
        exact ω.2.2 _ _ _ h1 h2⟩

lemma Om.ext' {ω ω' : Om} (h1 : ∀ i, ω.lab i = ω'.lab i) (h2 : ∀ i j, ω.rel i j = ω'.rel i j) :
    ω = ω' :=
  Subtype.ext (Prod.ext (funext h1) (funext fun i => funext fun j => h2 i j))

lemma tr_reorder {k j : ℕ} (hk : k ≤ j) (ω : Om) (s : Equiv.Perm (Fin j))
    (hs : IsLinExt j (ω.res j) s) :
    tr k (reorder ω j s hs) = wd ω fun a : Fin k => (s (Fin.castLE hk a) : ℕ) := by
  apply Om.ext'
  · intro i
    simp only [tr, wd, Om.lab, reorder]
    by_cases h : i < k
    · rw [ite_eq_left h, dite_eq_left h, lift_lt s ⟨i, h.trans_le hk⟩]; rfl
    · rw [ite_eq_right h, dite_eq_right h]
  · intro a b
    have hsub := (reorder ω j s hs).2.1 a b
    simp only [tr, wd, Om.rel]
    by_cases h : a < b ∧ b < k
    · rw [dite_eq_left h]
      simp only [h.2, decide_true, Bool.true_and, reorder, Om.rel]
      rw [lift_lt s ⟨a, (h.1.trans h.2).trans_le hk⟩, lift_lt s ⟨b, h.2.trans_le hk⟩]; rfl
    · rw [dite_eq_right h]
      by_contra hc
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact h ⟨hsub hc.2, hc.1⟩

lemma wd_reorder {k n : ℕ} (ω : Om) (s : Equiv.Perm (Fin n)) (hs : IsLinExt n (ω.res n) s)
    (u : Fin k → ℕ) : wd (reorder ω n s hs) u = wd ω fun a => lift n s (u a) := rfl

/-- The first `n` integers with the order of `ω`. -/
def Pt (_ω : Om) (n : ℕ) : Type := Fin n

instance (ω : Om) (n : ℕ) : Fintype (Pt ω n) := inferInstanceAs (Fintype (Fin n))
instance (ω : Om) (n : ℕ) : DecidableEq (Pt ω n) := inferInstanceAs (DecidableEq (Fin n))

instance (ω : Om) (n : ℕ) : PartialOrder (Pt ω n) where
  le a b := a = b ∨ ω.res n a b = true
  lt a b := ω.res n a b = true
  le_refl a := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    exact Or.inr (ω.2.2 _ _ _ h1 h2)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact lt_irrefl _ (ω.2.1 _ _ h)
      · exact lt_asymm (ω.2.1 _ _ h) (ω.2.1 _ _ h')
    · rintro ⟨rfl | h, h'⟩
      · exact absurd (Or.inl rfl) h'
      · exact h
  le_antisymm a b h1 h2 := by
    rcases h1 with h1 | h1
    · exact h1
    rcases h2 with h2 | h2
    · exact h2.symm
    exact absurd (ω.2.1 _ _ h1) (lt_asymm (ω.2.1 _ _ h2))

lemma Pt.lt_def {ω : Om} {n : ℕ} {a b : Pt ω n} : a < b ↔ ω.res n a b = true := Iff.rfl

/-- The ordering of `Pt ω n` attached to a permutation. -/
def ord (ω : Om) {n : ℕ} (s : Equiv.Perm (Fin n)) : Pt ω n ≃ Fin n := s.symm

lemma ord_mem {ω : Om} {n : ℕ} {s : Equiv.Perm (Fin n)} :
    ord ω s ∈ (linearExtensions : Finset (Pt ω n ≃ Fin n)) ↔ s ∈ linExts n (ω.res n) := by
  rw [mem_linExts]
  simp only [linearExtensions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a b hab
    have : s.symm (s a) < s.symm (s b) := h (s a) (s b) hab
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · intro h a b hab
    refine h (s.symm a) (s.symm b) ?_
    have ha : s (s.symm a) = a := s.apply_symm_apply a
    have hb : s (s.symm b) = b := s.apply_symm_apply b
    rw [ha, hb]; exact hab

lemma sum_LE (ω : Om) (n : ℕ) (Y : (Pt ω n ≃ Fin n) → ℝ) :
    ∑ σ ∈ (linearExtensions : Finset (Pt ω n ≃ Fin n)), Y σ = ∑ s ∈ linExts n (ω.res n), Y (ord ω s) := by
  symm
  refine Finset.sum_bij (fun s _ => ord ω s) (fun s hs => ord_mem.2 hs)
    (fun s _ t _ h => Equiv.symm_bijective.injective h) (fun σ hσ => ?_) fun _ _ => rfl
  exact ⟨σ.symm, ord_mem.1 (by exact hσ), by ext; rfl⟩

lemma card_LE (ω : Om) (n : ℕ) :
    ((linearExtensions : Finset (Pt ω n ≃ Fin n)).card : ℝ) = (linExts n (ω.res n)).card := by
  have := sum_LE ω n fun _ => 1
  simpa using this

/-- The average `ν^j(f ∘ tr k)(ω)`, written as a finite sum. -/
noncomputable def X (f : Om → ℝ) (k j : ℕ) (hk : k ≤ j) (ω : Om) : ℝ :=
  (∑ s ∈ linExts j (ω.res j), f (wd ω fun a : Fin k => (s (Fin.castLE hk a) : ℕ))) /
    (linExts j (ω.res j)).card

lemma card_pos (ω : Om) (j : ℕ) : (0 : ℝ) < (linExts j (ω.res j)).card := by
  exact_mod_cast Finset.card_pos.2 ⟨1, one_mem_linExts ω j⟩

/-- Along a linear extension `s` of the first `n` elements, `X` is the mean over the orderings of
the first `k + l` elements. -/
lemma X_reorder (f : Om → ℝ) {k l n : ℕ} (hn : k + l ≤ n) (ω : Om) {s : Equiv.Perm (Fin n)}
    (hs : IsLinExt n (ω.res n) s) :
    X f k (k + l) (Nat.le_add_right k l) (reorder ω n s hs) =
      mean k l (fun u : Fin k → Pt ω n => f (wd ω fun a => (show Fin n from u a : ℕ)))
        (Dj (k + l) (ord ω s)) := by
  set ω' := reorder ω n s hs
  set D := Dj (k + l) (ord ω s)
  set ψ : Equiv.Perm (Fin (k + l)) → Fin (k + l) → Pt ω n := fun t a => s (Fin.castLE hn (t a))
  have hrel : ∀ a b : Fin (k + l), ω'.res (k + l) a b =
      ω.res n (s (Fin.castLE hn a)) (s (Fin.castLE hn b)) := by
    intro a b
    change ω.rel (lift n s a) (lift n s b) = ω.rel _ _
    rw [show (a : ℕ) = ((Fin.castLE hn a : Fin n) : ℕ) from rfl,
      show (b : ℕ) = ((Fin.castLE hn b : Fin n) : ℕ) from rfl, lift_lt, lift_lt]
  have hψinj : ∀ t, Function.Injective (ψ t) := fun t a b h =>
    t.injective (Fin.castLE_injective hn (s.injective h))
  have hcard : D.card = k + l := card_Dj hn _
  have hψD : ∀ t a, ψ t a ∈ D := fun t a => by
    rw [mem_Dj]
    change ((s.symm (s (Fin.castLE hn (t a))) : Fin n) : ℕ) < k + l
    rw [Equiv.symm_apply_apply]; exact (t a).2
  have hmem : ∀ t ∈ linExts (k + l) (ω'.res (k + l)), ψ t ∈ LX (k + l) D := by
    intro t ht
    refine mem_LX.2 ⟨hψinj t, ?_, fun a b hab => ?_⟩
    · refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a _ => hψD t a) ?_
      rw [Finset.card_image_of_injective _ (hψinj t), hcard]; simp
    · exact mem_linExts.1 ht a b (by rw [hrel]; exact hab)
  have hinj : ∀ t t', ψ t = ψ t' → t = t' := fun t t' h => by
    ext a
    exact congrArg Fin.val (Fin.castLE_injective hn (s.injective (congrFun h a)))
  have hsurj : ∀ w ∈ LX (k + l) D, ∃ t ∈ linExts (k + l) (ω'.res (k + l)), ψ t = w := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := mem_LX.1 hw
    have hlt : ∀ a, ((s.symm (w a) : Fin n) : ℕ) < k + l := fun a => by
      have : w a ∈ D := h2.subset (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      exact mem_Dj.1 this
    have hi : Function.Injective fun a => (⟨(s.symm (w a) : Fin n), hlt a⟩ : Fin (k + l)) := by
      intro a b hab
      have hv : ((s.symm (w a) : Fin n) : ℕ) = (s.symm (w b) : Fin n) := by
        have h := congrArg Fin.val hab
        exact h
      exact h1 (s.symm.injective (Fin.ext hv))
    set t := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi)
    have ht : ψ t = w := by
      funext a
      change s (Fin.castLE hn (t a)) = w a
      have : Fin.castLE hn (t a) = s.symm (w a) := Fin.ext rfl
      rw [this]; exact s.apply_symm_apply (w a)
    refine ⟨t, mem_linExts.2 fun a b hab => h3 a b ?_, ht⟩
    rw [hrel] at hab
    rw [← ht]; exact hab
  have hsum : ∀ Y : (Fin (k + l) → Pt ω n) → ℝ,
      ∑ t ∈ linExts (k + l) (ω'.res (k + l)), Y (ψ t) = ∑ w ∈ LX (k + l) D, Y w := fun Y =>
    Finset.sum_bij (fun t _ => ψ t) hmem (fun t _ t' _ h => hinj t t' h)
      (fun w hw => by obtain ⟨t, ht, h⟩ := hsurj w hw; exact ⟨t, ht, h⟩) fun _ _ => rfl
  have hc : ((linExts (k + l) (ω'.res (k + l))).card : ℝ) = (LX (k + l) D).card := by
    have := hsum fun _ => 1
    simpa using this
  unfold X mean
  rw [hc, ← hsum fun w => f (wd ω fun a => (show Fin n from w (Fin.castAdd l a) : ℕ))]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [wd_reorder]
  congr 2
  funext a
  exact lift_lt s (Fin.castLE hn (t (Fin.castAdd l a)))

lemma integral_nu (n : ℕ) (ω : Om) (g : Om → ℝ) (hg : StronglyMeasurable g) :
    ∫ ω', g ω' ∂(nuMeasure n ω) = (∑ s ∈ (linExts n (ω.res n)).attach,
      g (reorder ω n s.1 (mem_linExts.1 s.2))) / (linExts n (ω.res n)).card := by
  unfold nuMeasure
  rw [integral_smul_measure, integral_finsetSum_measure fun s _ => integrable_dirac' hg (by simp)]
  simp only [integral_dirac' g _ hg, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [div_eq_inv_mul]

/-- **Uniform concentration of `ν^j(f ∘ tr k)` under `ν^n(ω)`.** -/
theorem conc_nu {f : Om → ℝ} {C ε : ℝ} (hf : ∀ ω, |f ω| ≤ C) (k : ℕ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hm : ∀ l, StronglyMeasurable (X f k (k + l) (Nat.le_add_right k l))) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ ω : Om, ∀ n ≥ k + l, ∃ c, |c| ≤ C ∧
      ∫ ω', |X f k (k + l) (Nat.le_add_right k l) ω' - c| ∂(nuMeasure n ω) ≤ ε := by
  obtain ⟨l₀, h⟩ := conc k hC hε
  refine ⟨l₀, fun l hl ω n hn => ?_⟩
  have hcard : Fintype.card (Pt ω n) = n := Fintype.card_fin n
  obtain ⟨c, hc, hs⟩ := h l hl (Pt ω n) n hcard hn
    ⟨ord ω 1, ord_mem.2 (one_mem_linExts ω n)⟩
    (fun u : Fin k → Pt ω n => f (wd ω fun a => (show Fin n from u a : ℕ))) fun u => hf _
  refine ⟨c, hc, ?_⟩
  have hsm : StronglyMeasurable fun ω' => |X f k (k + l) (Nat.le_add_right k l) ω' - c| :=
    ((hm l).sub stronglyMeasurable_const).norm
  rw [integral_nu n ω _ hsm, div_le_iff₀ (card_pos ω n)]
  rw [sum_LE, card_LE, ← Finset.sum_attach] at hs
  refine le_trans (le_of_eq ?_) hs
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [X_reorder f hn ω (mem_linExts.1 s.2)]

end BL
