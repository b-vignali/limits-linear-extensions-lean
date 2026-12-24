module

public import CP.Box

/-!
# A Fishburn-type inequality for volumes of order polytopes

`U ⊆ I ⊆ D`, `I` a down-set of `D`, `U` a down-set of `I`:
`vol O(D) · vol O(I ∖ U) ≤ vol O(D ∖ U) · vol O(I)`.
Discrete version by the FKG inequality on maps to `Fin M`, then `M → ∞`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BL

open CP Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- Monotone maps `S → Fin M`, extended by `0`. -/
noncomputable def Cm (M : ℕ) [NeZero M] (S : Finset α) : Finset (α → Fin M) :=
  Finset.univ.filter fun f => (∀ i ∈ S, ∀ j ∈ S, i ≤ j → f i ≤ f j) ∧ ∀ i ∉ S, f i = 0

variable {M : ℕ} [NeZero M]

lemma mem_Cm {S : Finset α} {f : α → Fin M} :
    f ∈ Cm M S ↔ (∀ i ∈ S, ∀ j ∈ S, i ≤ j → f i ≤ f j) ∧ ∀ i ∉ S, f i = 0 := by simp [Cm]

/-- Lower extensions. -/
noncomputable def lo (M : ℕ) [NeZero M] (U K : Finset α) (h : α → Fin M) : Finset (α → Fin M) :=
  (Cm M U).filter fun g => ∀ i ∈ U, ∀ j ∈ K, i ≤ j → g i ≤ h j

/-- Upper extensions. -/
noncomputable def up (M : ℕ) [NeZero M] (E K : Finset α) (h : α → Fin M) : Finset (α → Fin M) :=
  (Cm M E).filter fun g => ∀ i ∈ K, ∀ j ∈ E, i ≤ j → h i ≤ g j

lemma lo_mono (U K : Finset α) : Monotone fun h : α → Fin M => (lo M U K h).card := by
  intro h h' hh
  refine Finset.card_le_card fun g hg => ?_
  simp only [lo, Finset.mem_filter] at hg ⊢
  exact ⟨hg.1, fun i hi j hj hij => (hg.2 i hi j hj hij).trans (hh j)⟩

lemma up_anti (E K : Finset α) : Antitone fun h : α → Fin M => (up M E K h).card := by
  intro h h' hh
  refine Finset.card_le_card fun g hg => ?_
  simp only [up, Finset.mem_filter] at hg ⊢
  exact ⟨hg.1, fun i hi j hj hij => (hh i).trans (hg.2 i hi j hj hij)⟩

/-- Restriction, extended by `0`. -/
def rs (S : Finset α) (f : α → Fin M) : α → Fin M := fun x => if x ∈ S then f x else 0

lemma rs_mem {S T : Finset α} (hST : S ⊆ T) {f : α → Fin M} (hf : f ∈ Cm M T) :
    rs S f ∈ Cm M S := by
  rw [mem_Cm] at hf ⊢
  refine ⟨fun i hi j hj hij => ?_, fun i hi => by simp [rs, hi]⟩
  simpa [rs, hi, hj] using hf.1 i (hST hi) j (hST hj) hij

lemma count_D {D I U : Finset α} (hID : I ⊆ D) (hUI : U ⊆ I) :
    (Cm M D).card ≤ ∑ h ∈ Cm M (I \ U), (lo M U (I \ U) h).card * (up M (D \ I) (I \ U) h).card := by
  have hK : I \ U ⊆ D := Finset.sdiff_subset.trans hID
  simp_rw [← Finset.card_product]
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun f => ⟨rs (I \ U) f, (rs U f, rs (D \ I) f)⟩) ?_ ?_
  · intro f hf
    have hf : f ∈ Cm M D := hf
    have hf' := mem_Cm.1 hf
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product, lo, up,
      Finset.mem_filter]
    refine ⟨rs_mem hK hf, ⟨rs_mem (hUI.trans hID) hf, fun i hi j hj hij => ?_⟩,
      ⟨rs_mem Finset.sdiff_subset hf, fun i hi j hj hij => ?_⟩⟩
    · simpa only [rs, hi, hj, ite_true] using hf'.1 i (hID (hUI hi)) j (hK hj) hij
    · simpa only [rs, hi, hj, ite_true] using hf'.1 i (hK hi) j (Finset.sdiff_subset hj) hij
  · intro f hf g hg hfg
    have hf := (mem_Cm.1 (show f ∈ Cm M D from hf)).2
    have hg := (mem_Cm.1 (show g ∈ Cm M D from hg)).2
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at hfg
    obtain ⟨h1, h2, h3⟩ := hfg
    funext x
    have e1 := congrFun h1 x
    have e2 := congrFun h2 x
    have e3 := congrFun h3 x
    simp only [rs, Finset.mem_sdiff] at e1 e2 e3
    by_cases hD : x ∈ D
    · by_cases hI : x ∈ I
      · by_cases hU : x ∈ U
        · simpa [hU] using e2
        · simpa [hU, hI] using e1
      · simpa [hI, hD] using e3
    · rw [hf x hD, hg x hD]

/-- Gluing. -/
def gl (S : Finset α) (g h : α → Fin M) : α → Fin M := fun x => if x ∈ S then g x else h x

lemma count_I {I U : Finset α} (hUI : U ⊆ I) (hU : ∀ x ∈ U, ∀ y ∈ I, y ≤ x → y ∈ U) :
    ∑ h ∈ Cm M (I \ U), (lo M U (I \ U) h).card ≤ (Cm M I).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => gl U p.2 p.1) ?_ ?_
  · rintro ⟨h, g⟩ hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, lo, Finset.mem_filter] at hp
    obtain ⟨hh, hg, hgh⟩ := hp
    rw [mem_Cm] at hh hg
    refine Finset.mem_coe.2 (mem_Cm.2 ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩)
    · by_cases hiU : i ∈ U <;> by_cases hjU : j ∈ U
      · simpa [gl, hiU, hjU] using hg.1 i hiU j hjU hij
      · simpa [gl, hiU, hjU] using hgh i hiU j (Finset.mem_sdiff.2 ⟨hj, hjU⟩) hij
      · exact absurd (hU j hjU i hi hij) hiU
      · simpa [gl, hiU, hjU] using hh.1 i (Finset.mem_sdiff.2 ⟨hi, hiU⟩) j
          (Finset.mem_sdiff.2 ⟨hj, hjU⟩) hij
    · have : i ∉ U := fun h => hi (hUI h)
      simp only [gl, this, ite_false]
      exact hh.2 i fun h => hi (Finset.mem_sdiff.1 h).1
  · rintro ⟨h, g⟩ hp ⟨h', g'⟩ hp' he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, lo, Finset.mem_filter] at hp hp'
    have a1 := (mem_Cm.1 hp.1).2
    have a2 := (mem_Cm.1 hp.2.1).2
    have b1 := (mem_Cm.1 hp'.1).2
    have b2 := (mem_Cm.1 hp'.2.1).2
    have e : ∀ x, gl U g h x = gl U g' h' x := fun x => congrFun he x
    have hh : h = h' := by
      funext x
      by_cases hx : x ∈ U
      · rw [a1 x (by simp [hx]), b1 x (by simp [hx])]
      · simpa [gl, hx] using e x
    have hg : g = g' := by
      funext x
      by_cases hx : x ∈ U
      · simpa [gl, hx] using e x
      · rw [a2 x hx, b2 x hx]
    subst hh hg; rfl

lemma count_E {D I U : Finset α} (hID : I ⊆ D) (hUI : U ⊆ I)
    (hI : ∀ x ∈ I, ∀ y ∈ D, y ≤ x → y ∈ I) :
    ∑ h ∈ Cm M (I \ U), (up M (D \ I) (I \ U) h).card ≤ (Cm M (D \ U)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => gl (D \ I) p.2 p.1) ?_ ?_
  · rintro ⟨h, g⟩ hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, up, Finset.mem_filter] at hp
    obtain ⟨hh, hg, hgh⟩ := hp
    rw [mem_Cm] at hh hg
    refine Finset.mem_coe.2 (mem_Cm.2 ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩)
    · obtain ⟨hiD, hiU⟩ := Finset.mem_sdiff.1 hi
      obtain ⟨hjD, hjU⟩ := Finset.mem_sdiff.1 hj
      by_cases hiI : i ∈ I <;> by_cases hjI : j ∈ I
      · simpa [gl, hiI, hjI] using hh.1 i (Finset.mem_sdiff.2 ⟨hiI, hiU⟩) j
          (Finset.mem_sdiff.2 ⟨hjI, hjU⟩) hij
      · simpa [gl, hiI, hjI, hjD] using hgh i (Finset.mem_sdiff.2 ⟨hiI, hiU⟩) j
          (Finset.mem_sdiff.2 ⟨hjD, hjI⟩) hij
      · exact absurd (hI j hjI i hiD hij) hiI
      · simpa [gl, hiI, hjI, hiD, hjD] using hg.1 i (Finset.mem_sdiff.2 ⟨hiD, hiI⟩) j
          (Finset.mem_sdiff.2 ⟨hjD, hjI⟩) hij
    · have h1 : i ∉ D \ I := fun h => hi (by
        obtain ⟨a, b⟩ := Finset.mem_sdiff.1 h
        exact Finset.mem_sdiff.2 ⟨a, fun c => b (hUI c)⟩)
      simp only [gl, h1, ite_false]
      exact hh.2 i fun h => hi (by
        obtain ⟨a, b⟩ := Finset.mem_sdiff.1 h
        exact Finset.mem_sdiff.2 ⟨hID a, b⟩)
  · rintro ⟨h, g⟩ hp ⟨h', g'⟩ hp' he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, up, Finset.mem_filter] at hp hp'
    have a1 := (mem_Cm.1 hp.1).2
    have a2 := (mem_Cm.1 hp.2.1).2
    have b1 := (mem_Cm.1 hp'.1).2
    have b2 := (mem_Cm.1 hp'.2.1).2
    have e : ∀ x, gl (D \ I) g h x = gl (D \ I) g' h' x := fun x => congrFun he x
    have hh : h = h' := by
      funext x
      by_cases hx : x ∈ D \ I
      · have : x ∉ I \ U := fun c => (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 c).1
        rw [a1 x this, b1 x this]
      · have := e x
        simp only [gl, hx, ite_false] at this
        exact this
    have hg : g = g' := by
      funext x
      by_cases hx : x ∈ D \ I
      · have := e x
        simp only [gl, hx, ite_true] at this
        exact this
      · rw [a2 x hx, b2 x hx]
    subst hh hg; rfl

lemma sum_ind {β : Type*} [Fintype β] (s : Finset β) (f : β → ℝ) :
    ∑ x, (if x ∈ s then (1 : ℝ) else 0) * f x = ∑ x ∈ s, f x := by
  simp [Finset.sum_ite_mem]

lemma alg {U C B W X : ℝ} (h : U * (C * B - W) ≤ C * (U * B - X)) : C * X ≤ U * W := by
  ring_nf at h ⊢; linarith

/-- Negative correlation on a sublattice, from the FKG inequality. -/
lemma neg_corr {L : Type*} [DistribLattice L] [Fintype L] (K : Finset L)
    (hinf : ∀ a ∈ K, ∀ b ∈ K, a ⊓ b ∈ K) (hsup : ∀ a ∈ K, ∀ b ∈ K, a ⊔ b ∈ K) (u w : L → ℝ)
    (hu0 : ∀ h, 0 ≤ u h) (hu : Monotone u) (hw : Antitone w) (B : ℝ) (hB : ∀ h, w h ≤ B) :
    (K.card : ℝ) * ∑ h ∈ K, u h * w h ≤ (∑ h ∈ K, u h) * ∑ h ∈ K, w h := by
  have hfkg := fkg (μ := fun h => if h ∈ K then (1 : ℝ) else 0) (f := u) (g := fun h => B - w h)
    (fun h => by dsimp only; split_ifs <;> simp) hu0 (fun h => sub_nonneg.2 (hB h)) hu
    (fun a b hab => sub_le_sub_left (hw hab) B)
    (fun a b => by
      by_cases ha : a ∈ K
      · by_cases hb : b ∈ K
        · simp [ha, hb, hinf a ha b hb, hsup a ha b hb]
        · simp only [hb, ite_false, mul_zero]
          split_ifs <;> simp
      · simp only [ha, ite_false, zero_mul]
        split_ifs <;> simp)
  rw [sum_ind, sum_ind, sum_ind] at hfkg
  have e1 : ∑ a : L, (if a ∈ K then (1 : ℝ) else 0) = K.card := by simp
  rw [e1] at hfkg
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hfkg
  rw [← Finset.sum_mul] at hfkg
  exact alg (B := B) (by linarith)

/-- The discrete inequality. -/
lemma disc {D I U : Finset α} (hID : I ⊆ D) (hUI : U ⊆ I)
    (hI : ∀ x ∈ I, ∀ y ∈ D, y ≤ x → y ∈ I) (hU : ∀ x ∈ U, ∀ y ∈ I, y ≤ x → y ∈ U) :
    ((Cm M D).card : ℝ) * (Cm M (I \ U)).card ≤ (Cm M (D \ U)).card * (Cm M I).card := by
  have key := neg_corr (Cm M (I \ U))
    (fun a ha b hb => by
      rw [mem_Cm] at ha hb ⊢
      exact ⟨fun i hi j hj hij => inf_le_inf (ha.1 i hi j hj hij) (hb.1 i hi j hj hij),
        fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩)
    (fun a ha b hb => by
      rw [mem_Cm] at ha hb ⊢
      exact ⟨fun i hi j hj hij => sup_le_sup (ha.1 i hi j hj hij) (hb.1 i hi j hj hij),
        fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩)
    (fun h => ((lo M U (I \ U) h).card : ℝ)) (fun h => ((up M (D \ I) (I \ U) h).card : ℝ))
    (fun h => Nat.cast_nonneg _) (fun a b hab => Nat.cast_le.2 (lo_mono U (I \ U) hab))
    (fun a b hab => Nat.cast_le.2 (up_anti (D \ I) (I \ U) hab))
    ((Finset.univ : Finset (α → Fin M)).card : ℝ)
    (fun h => Nat.cast_le.2 (Finset.card_le_card (Finset.subset_univ _)))
  have c1 : ((Cm M D).card : ℝ) ≤ ∑ h ∈ Cm M (I \ U),
      ((lo M U (I \ U) h).card : ℝ) * (up M (D \ I) (I \ U) h).card := by
    exact_mod_cast count_D (M := M) hID hUI
  have c2 : ∑ h ∈ Cm M (I \ U), ((lo M U (I \ U) h).card : ℝ) ≤ (Cm M I).card := by
    exact_mod_cast count_I (M := M) hUI hU
  have c3 : ∑ h ∈ Cm M (I \ U), ((up M (D \ I) (I \ U) h).card : ℝ) ≤ (Cm M (D \ U)).card := by
    exact_mod_cast count_E (M := M) hID hUI hI
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg _)).trans (key.trans ?_)
  rw [mul_comm ((Cm M (D \ U)).card : ℝ)]
  exact mul_le_mul c2 c3 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ### From counts to volumes -/

/-- Volume of the order polytope, as a real number. -/
noncomputable def vo (S : Finset α) : ℝ := (volume (OPs S)).toReal

lemma vo_pos (S : Finset α) : 0 < vo S :=
  ENNReal.toReal_pos (volume_OPs_ne_zero S)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (volume_OPs_le_one S))

lemma vol_eq (S : Finset α) : volume (OPs S) = ENNReal.ofReal (vo S) :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (volume_OPs_le_one S))).symm

lemma vo_le (S : Finset α) : vo S * (M : ℝ) ^ S.card ≤ (Cm M S).card := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  set cell : (α → Fin M) → Set (S → ℝ) := fun h =>
    Set.pi univ fun i : S => Icc (((h i : ℕ) : ℝ) / M) ((((h i : ℕ) : ℝ) + 1) / M)
  have hc : ∀ h, volume (cell h) = ENNReal.ofReal ((1 / M : ℝ) ^ S.card) := by
    intro h
    simp only [cell]
    rw [volume_pi_pi]
    have : ∀ i : S, volume (Icc (((h i : ℕ) : ℝ) / M) ((((h i : ℕ) : ℝ) + 1) / M))
        = ENNReal.ofReal (1 / M) := by
      intro i; rw [Real.volume_Icc]; congr 1; field_simp; ring
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.ofReal_pow (by positivity)]
  have hsub : OPs S ⊆ ⋃ h ∈ Cm M S, cell h := by
    intro f hf
    have key : ∀ x : ℝ, min ⌊(M : ℝ) * x⌋₊ (M - 1) < M := fun x =>
      (min_le_right _ _).trans_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne M)) one_pos)
    set h : α → Fin M := fun x => if hx : x ∈ S then ⟨_, key (f ⟨x, hx⟩)⟩ else 0
    have hh : ∀ i : S, ((h i : Fin M) : ℕ) = min ⌊(M : ℝ) * f i⌋₊ (M - 1) := by
      intro i; simp [h, i.2]
    refine Set.mem_iUnion₂.2 ⟨h, ?_, ?_⟩
    · refine mem_Cm.2 ⟨fun i hi j hj hij => ?_, fun i hi => by simp [h, hi]⟩
      rw [Fin.le_def, hh ⟨i, hi⟩, hh ⟨j, hj⟩]
      refine min_le_min_right _ (Nat.floor_le_floor ?_)
      exact mul_le_mul_of_nonneg_left (hf.2 ⟨i, hi⟩ ⟨j, hj⟩ hij) hM.le
    · intro i _
      have h0 := (hf.1 i).1
      have h1 := (hf.1 i).2
      have hf1 := Nat.floor_le (mul_nonneg hM.le h0)
      have hf2 := Nat.lt_floor_add_one ((M : ℝ) * f i)
      have hM1 : ((M - 1 : ℕ) : ℝ) = M - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne M))]; simp
      rw [Set.mem_Icc, hh i, div_le_iff₀ hM, le_div_iff₀ hM, Nat.cast_min, hM1]
      constructor
      · exact (min_le_left _ _).trans (by linarith)
      · rcases min_cases (⌊(M : ℝ) * f i⌋₊ : ℝ) ((M : ℝ) - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
        · linarith
        · nlinarith
  have h1 : volume (OPs S) ≤ (Cm M S).card * ENNReal.ofReal ((1 / M : ℝ) ^ S.card) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp [hc]
  have h2 : vo S ≤ (Cm M S).card * (1 / M : ℝ) ^ S.card := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  calc vo S * (M : ℝ) ^ S.card ≤ (Cm M S).card * (1 / M : ℝ) ^ S.card * (M : ℝ) ^ S.card :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, one_div_mul_cancel hM.ne', one_pow, mul_one]

lemma le_vo (S : Finset α) : ((Cm M S).card : ℝ) ≤ vo S * ((M : ℝ) + S.card) ^ S.card := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  set N : ℝ := (M : ℝ) + S.card
  have hN : 0 < N := by positivity
  set v : (α → Fin M) → S → ℕ := fun h i => (h i : ℕ) + rk S i
  set cell : (α → Fin M) → Set (S → ℝ) := fun h =>
    Set.pi univ fun i : S => Ico ((v h i : ℝ) / N) (((v h i : ℝ) + 1) / N)
  have hc : ∀ h, volume (cell h) = ENNReal.ofReal ((1 / N) ^ S.card) := by
    intro h
    simp only [cell]
    rw [volume_pi_pi]
    have : ∀ i : S, volume (Ico ((v h i : ℝ) / N) (((v h i : ℝ) + 1) / N))
        = ENNReal.ofReal (1 / N) := by
      intro i; rw [Real.volume_Ico]; congr 1; field_simp; ring
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.ofReal_pow (by positivity)]
  have hsub : (⋃ h ∈ Cm M S, cell h) ⊆ OPs S := by
    refine Set.iUnion₂_subset fun h hh f hf => ?_
    have hf' : ∀ i : S, (v h i : ℝ) / N ≤ f i ∧ f i < ((v h i : ℝ) + 1) / N := fun i => hf i trivial
    refine ⟨fun i => ⟨le_trans (by positivity) (hf' i).1, (hf' i).2.le.trans ?_⟩, fun i j hij => ?_⟩
    · rw [div_le_one hN]
      have a := (h i).2
      have b := rk_le S i
      have : v h i + 1 ≤ M + S.card := by simp only [v]; omega
      simp only [N]
      exact_mod_cast this
    · rcases hij.lt_or_eq with hlt | he
      · have a := (mem_Cm.1 hh).1 i i.2 j j.2 hij
        have b := rk_lt_of_lt hlt
        have : v h i + 1 ≤ v h j := by
          have := Fin.le_def.1 a
          simp only [v]; omega
        refine (hf' i).2.le.trans (le_trans ?_ (hf' j).1)
        exact div_le_div_of_nonneg_right (by exact_mod_cast this) hN.le
      · rw [Subtype.ext he]
  have hdisj : (↑(Cm M S) : Set (α → Fin M)).PairwiseDisjoint cell := by
    intro h hh h' hh' hne
    rw [Function.onFun, Set.disjoint_left]
    intro f hf hf'
    apply hne
    funext x
    by_cases hx : x ∈ S
    · have a := hf ⟨x, hx⟩ trivial
      have b := hf' ⟨x, hx⟩ trivial
      simp only [Set.mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN] at a b
      have e1 : v h ⟨x, hx⟩ < v h' ⟨x, hx⟩ + 1 := by exact_mod_cast a.1.trans_lt b.2
      have e2 : v h' ⟨x, hx⟩ < v h ⟨x, hx⟩ + 1 := by exact_mod_cast b.1.trans_lt a.2
      simp only [v] at e1 e2
      exact Fin.ext (by omega)
    · rw [(mem_Cm.1 (Finset.mem_coe.1 hh)).2 x hx, (mem_Cm.1 (Finset.mem_coe.1 hh')).2 x hx]
  have hmeas : ∀ h ∈ Cm M S, MeasurableSet (cell h) := fun h _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h1 := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj hmeas] at h1
  simp only [hc, Finset.sum_const, nsmul_eq_mul] at h1
  rw [vol_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (vo_pos S).le] at h1
  calc ((Cm M S).card : ℝ) = (Cm M S).card * (1 / N) ^ S.card * N ^ S.card := by
        rw [mul_assoc, ← mul_pow, one_div_mul_cancel hN.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Fishburn-type inequality** for volumes of order polytopes. -/
theorem vo_ideal {D I U : Finset α} (hID : I ⊆ D) (hUI : U ⊆ I)
    (hI : ∀ x ∈ I, ∀ y ∈ D, y ≤ x → y ∈ I) (hU : ∀ x ∈ U, ∀ y ∈ I, y ≤ x → y ∈ U) :
    vo D * vo (I \ U) ≤ vo (D \ U) * vo I := by
  set a := (D \ U).card
  set b := I.card
  have hab : D.card + (I \ U).card = a + b := by
    have h1 := Finset.card_sdiff_add_card_eq_card hUI
    have h2 := Finset.card_sdiff_add_card_eq_card (hUI.trans hID)
    omega
  have hlim : Tendsto (fun M : ℕ => vo (D \ U) * vo I * ((1 + (a : ℝ) / M) ^ a * (1 + (b : ℝ) / M) ^ b))
      atTop (𝓝 (vo (D \ U) * vo I * ((1 + 0) ^ a * (1 + 0) ^ b))) :=
    (((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ))).pow a).mul
      ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (b : ℝ))).pow b)).const_mul _
  simp only [add_zero, one_pow, mul_one] at hlim
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun M hM => ?_⟩)
  have : NeZero M := ⟨by omega⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h := disc (M := M) hID hUI hI hU
  have l1 := vo_le (M := M) D
  have l2 := vo_le (M := M) (I \ U)
  have u1 := le_vo (M := M) (D \ U)
  have u2 := le_vo (M := M) I
  have h' : vo D * (M : ℝ) ^ D.card * (vo (I \ U) * (M : ℝ) ^ (I \ U).card)
      ≤ vo (D \ U) * ((M : ℝ) + a) ^ a * (vo I * ((M : ℝ) + b) ^ b) :=
    (mul_le_mul l1 l2 (mul_nonneg (vo_pos _).le (by positivity)) (Nat.cast_nonneg _)).trans
      (h.trans (mul_le_mul u1 u2 (Nat.cast_nonneg _)
        (mul_nonneg (vo_pos _).le (by positivity))))
  have e1 : (M : ℝ) + a = M * (1 + (a : ℝ) / M) := by field_simp
  have e2 : (M : ℝ) + b = M * (1 + (b : ℝ) / M) := by field_simp
  rw [e1, e2, mul_pow, mul_pow] at h'
  have hp : (0 : ℝ) < (M : ℝ) ^ (a + b) := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  calc vo D * vo (I \ U) * (M : ℝ) ^ (a + b)
      = vo D * (M : ℝ) ^ D.card * (vo (I \ U) * (M : ℝ) ^ (I \ U).card) := by
        rw [← hab, pow_add]; ring
    _ ≤ _ := h'
    _ = _ := by rw [pow_add]; ring

end BL
