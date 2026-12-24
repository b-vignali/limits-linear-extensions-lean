module

public import BL.Decoupling

/-!
# Theorem 1.3 of the paper (uniform decoupling), for a finite poset `Q`

`σ : Q ≃ Fin N` lists the elements of `Q`; it is a linear extension when `x < y → σ x < σ y`
(`linearExtensions`).
-/

@[expose] public section

open Finset

namespace BL

open CP CP.Stanley Classical

section Dj
variable {β : Type*} [Fintype β]

lemma mem_Dj {m j : ℕ} {σ : β ≃ Fin m} {x : β} : x ∈ Dj j σ ↔ (σ x : ℕ) < j := by simp [Dj]

lemma card_Dj {m j : ℕ} (hj : j ≤ m) (σ : β ≃ Fin m) : (Dj j σ).card = j := by
  have : Dj j σ = (Finset.univ.image (Fin.castLE hj)).map σ.symm.toEmbedding := by
    ext x
    simp only [mem_Dj, Finset.mem_map_equiv, Finset.mem_image, Finset.mem_univ, true_and,
      Equiv.symm_symm]
    exact ⟨fun h => ⟨⟨σ x, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
  rw [this, Finset.card_map, Finset.card_image_of_injective _ (Fin.castLE_injective hj)]
  simp

end Dj

variable {Q : Type*} [Fintype Q] [DecidableEq Q] [PartialOrder Q]

lemma sum_LE_words {N : ℕ} (hN : Fintype.card Q = N) (F : (Fin N → Q) → ℝ) :
    ∑ σ ∈ (linearExtensions : Finset (Q ≃ Fin N)), F σ.symm = ∑ w ∈ LX N (Finset.univ : Finset Q), F w := by
  refine Finset.sum_bij (fun σ _ => ⇑σ.symm) (fun σ hσ => ?_) (fun σ _ τ _ h => ?_) (fun w hw => ?_)
    fun _ _ => rfl
  · refine mem_LX.2 ⟨σ.symm.injective, ?_, fun a b h => ?_⟩
    · ext x; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨σ x, by simp⟩
    · have := (mem_filter.1 hσ).2 _ _ h
      simpa using this
  · exact Equiv.symm_bijective.injective (DFunLike.coe_injective h)
  · obtain ⟨h1, h2, h3⟩ := mem_LX.1 hw
    have hb : Function.Bijective w := (Fintype.bijective_iff_injective_and_card w).2 ⟨h1, by simp [hN]⟩
    refine ⟨(Equiv.ofBijective w hb).symm, mem_filter.2 ⟨mem_univ _, fun x y hxy => ?_⟩, rfl⟩
    refine h3 _ _ ?_
    have e : ∀ x, w ((Equiv.ofBijective w hb).symm x) = x := fun x =>
      (Equiv.ofBijective w hb).apply_symm_apply x
    rw [e, e]; exact hxy

omit [PartialOrder Q] in
lemma pref_symm {j r : ℕ} (σ : Q ≃ Fin (j + r)) : pref (j := j) (r := r) (⇑σ.symm) = Dj j σ := by
  ext x
  simp only [pref, mem_image, mem_univ, true_and, mem_Dj]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨⟨σ x, h⟩, by rw [show Fin.castAdd r ⟨(σ x : ℕ), h⟩ = σ x from rfl]; simp⟩

/-- Averaging over the linear extensions with given `Ξ_j` is averaging over the linear extensions
of `Ξ_j`. -/
lemma sum_fiber {j r : ℕ} {A : Finset Q} (hlow : ∀ x ∈ A, ∀ y, y ≤ x → y ∈ A)
    (G : (Fin j → Q) → ℝ) :
    ∑ w ∈ (LX (j + r) (Finset.univ : Finset Q)).filter (fun w => pref (j := j) (r := r) w = A),
      G (fun a => w (Fin.castAdd r a)) =
    (LX r (Finset.univ \ A)).card * ∑ u ∈ LX j A, G u := by
  rw [← Finset.sum_fiberwise _ (fun w : Fin (j + r) → Q => fun a : Fin j => w (Fin.castAdd r a)),
    Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (LX j A))]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨h1, h2, h3⟩ := mem_LX.1 hu
    have e : ((LX (j + r) (Finset.univ : Finset Q)).filter (fun w => pref (j := j) (r := r) w = A)).filter
        (fun w => (fun a : Fin j => w (Fin.castAdd r a)) = u) = pre j r Finset.univ u := by
      ext w
      simp only [pre, mem_filter, and_assoc]
      refine and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [← h2, ← h]; rfl
    rw [e, Finset.sum_congr rfl (g := fun _ => G u) fun w hw => by rw [(mem_filter.1 hw).2],
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have a1 := le_pre (l := r) (D := (Finset.univ : Finset Q)) h1 h3 (subset_univ _)
      (fun x hx y _ hyx => by rw [h2] at hx ⊢; exact hlow x hx y hyx)
    rw [h2] at a1
    have a2 : (pre j r (Finset.univ : Finset Q) u).card ≤ (LX r (Finset.univ \ A)).card := by
      rcases (pre j r (Finset.univ : Finset Q) u).eq_empty_or_nonempty with h | h
      · rw [h]; simp
      · have := (pre_le h).2; rwa [h2] at this
    exact_mod_cast le_antisymm a2 a1
  · intro u _ hu
    refine Finset.sum_eq_zero fun w hw => absurd ?_ hu
    obtain ⟨hw', rfl⟩ := mem_filter.1 hw
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw'
    obtain ⟨h1, -, h3⟩ := mem_LX.1 hw1
    refine mem_LX.2 ⟨fun a b h => Fin.castAdd_injective j r (h1 h), hw2, fun a b h => ?_⟩
    have := Fin.lt_def.1 (h3 _ _ h)
    exact Fin.lt_def.2 (by simpa only [Fin.val_castAdd] using this)

lemma Dj_lower {N j : ℕ} {σ : Q ≃ Fin N} (hσ : σ ∈ (linearExtensions : Finset (Q ≃ Fin N))) :
    ∀ x ∈ Dj j σ, ∀ y, y ≤ x → y ∈ Dj j σ := by
  intro x hx y hyx
  rw [mem_Dj] at hx ⊢
  rcases hyx.lt_or_eq with hlt | rfl
  · have := Fin.lt_def.1 ((Finset.mem_filter.1 hσ).2 y x hlt)
    omega
  · exact hx

lemma condE_eq {k l r : ℕ} (hN : Fintype.card Q = k + l + r) (Φ : (Fin k → Q) → ℝ)
    {σ : Q ≃ Fin (k + l + r)} (hσ : σ ∈ (linearExtensions : Finset (Q ≃ Fin (k + l + r)))) :
    condE (k + l) (fun τ => Φ (first k (by omega) τ)) σ = mean k l Φ (Dj (k + l) σ) := by
  set A := Dj (k + l) σ
  have hA : A.card = k + l := card_Dj (by omega) σ
  have key : ∀ G : (Fin (k + l) → Q) → ℝ,
      ∑ τ ∈ (linearExtensions : Finset (Q ≃ Fin (k + l + r))).filter (fun τ => Dj (k + l) τ = A),
        G (fun a => τ.symm (Fin.castAdd r a)) =
      (LX r (Finset.univ \ A)).card * ∑ u ∈ LX (k + l) A, G u := by
    intro G
    rw [← sum_fiber (Dj_lower hσ) G, Finset.sum_filter, Finset.sum_filter,
      ← sum_LE_words hN fun w => if pref (j := k + l) (r := r) w = A then
        G (fun a => w (Fin.castAdd r a)) else 0]
    exact Finset.sum_congr rfl fun τ _ => by rw [pref_symm]
  have h1 := key fun u => Φ fun a => u (Fin.castAdd l a)
  have h2 := key fun _ => 1
  have hc : (0 : ℝ) < (LX r (Finset.univ \ A)).card := card_LX_pos (by
    have := Finset.card_sdiff_add_card_eq_card (subset_univ A)
    rw [hA, card_univ, hN] at this; omega)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  exact (congrArg₂ (· / ·) h1 h2).trans (mul_div_mul_left _ _ hc.ne')

/-- **Theorem 1.3 (uniform decoupling).** Let `Q` be a poset with `N` elements, `1 ≤ k ≤ j ≤ N`,
and let `h` be a function of the first `k` elements of a uniform linear extension, with values in
`[0,1]`. Then `E (E[h | Ξ_j] - E h)² ≤ k² (1/j - 1/N)`. -/
theorem uniform_decoupling {N k j : ℕ} (hN : Fintype.card Q = N) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hjN : j ≤ N) (h : (Fin k → Q) → ℝ) (h0 : ∀ u, 0 ≤ h u) (h1 : ∀ u, h u ≤ 1) :
    avg (linearExtensions : Finset (Q ≃ Fin N)) (fun σ =>
        (condE j (fun τ => h (first k (hkj.trans hjN) τ)) σ
          - avg (linearExtensions : Finset (Q ≃ Fin N)) fun τ => h (first k (hkj.trans hjN) τ)) ^ 2)
      ≤ (k : ℝ) ^ 2 * (1 / j - 1 / N) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkj
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjN
  have hD : (Finset.univ : Finset Q).card = k + l + r := by rw [card_univ, hN]
  have hD' : (Finset.univ : Finset Q).card = k + (l + r) := by rw [hD]; omega
  have hcard : ((linearExtensions : Finset (Q ≃ Fin (k + l + r))).card : ℝ) = (LX (k + l + r) (Finset.univ : Finset Q)).card := by
    have := sum_LE_words hN fun _ => 1
    simpa using this
  have hpos : (0 : ℝ) < (linearExtensions : Finset (Q ≃ Fin (k + l + r))).card := by rw [hcard]; exact card_LX_pos hD
  have hm : avg (linearExtensions : Finset (Q ≃ Fin (k + l + r))) (fun τ => h (first k (hkj.trans hjN) τ)) =
      mean k (l + r) h Finset.univ := by
    have := sum_LE_words hN fun w => h fun a => w (Fin.castLE (hkj.trans hjN) a)
    unfold avg first
    rw [this, hcard]
    have gen : ∀ (n : ℕ) (e : n = k + (l + r)) (hkn : k ≤ n),
        (∑ w ∈ LX n (Finset.univ : Finset Q), h fun a => w (Fin.castLE hkn a)) /
          (LX n (Finset.univ : Finset Q)).card = mean k (l + r) h Finset.univ := by
      rintro n rfl _; rfl
    exact gen _ (by omega) _
  have := (decoupling_words (by omega : 0 < k + l) h h0 h1 r Finset.univ hD).2
  rw [hm]
  unfold avg
  rw [div_le_iff₀ hpos, hcard, mul_comm _ ((LX _ _).card : ℝ)]
  refine le_trans (le_of_eq ?_) this
  rw [← sum_LE_words hN fun w => (mean k l h (pref w) - mean k (l + r) h Finset.univ) ^ 2]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  beta_reduce
  rw [condE_eq hN h hσ, pref_symm]

end BL
