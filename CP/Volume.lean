module

public import Mathlib
public import CP.KeyLemma

/-!
# From linear extensions to order polytopes: the volume form of Chan–Pak 8.1

For a finite poset `α`, `x` minimal, `y` maximal, `x ≠ y`, `Q = α ∖ {x,y}`:
`½ · vol O(α−y) · vol O(α−x) ≤ vol O(Q) · vol O(α)`.
Order polytopes of subposets `s : Finset α` live in `s → ℝ`.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Pointwise

set_option linter.unusedSectionVars false

namespace CP

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- Order polytope of the subposet on `s`, in `s → ℝ`. -/
def OPs (s : Finset α) : Set (s → ℝ) :=
  {f | (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ ∀ i j : s, (i : α) ≤ j → f i ≤ f j}

/-- The same constraints, on the big space `α → ℝ`. -/
def Cs (s : Finset α) : Set (α → ℝ) :=
  {f | (∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≤ j → f i ≤ f j}

lemma isClosed_Cs (s : Finset α) : IsClosed (Cs s) := by
  have : Cs s = (⋂ i ∈ s, {f : α → ℝ | 0 ≤ f i ∧ f i ≤ 1}) ∩
      ⋂ i ∈ s, ⋂ j ∈ s, {f : α → ℝ | i ≤ j → f i ≤ f j} := by
    ext f; simp [Cs]
  rw [this]
  refine IsClosed.inter (isClosed_biInter fun i _ => ?_)
    (isClosed_biInter fun i _ => isClosed_biInter fun j _ => ?_)
  · exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  · by_cases hij : i ≤ j
    · simpa [hij] using isClosed_le (continuous_apply i) (continuous_apply j)
    · simp [hij]

lemma isClosed_OPs (s : Finset α) : IsClosed (OPs s) := by
  have : OPs s = (⋂ i : s, {f : s → ℝ | 0 ≤ f i ∧ f i ≤ 1}) ∩
      ⋂ i : s, ⋂ j : s, {f : s → ℝ | (i : α) ≤ j → f i ≤ f j} := by
    ext f; simp [OPs]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => ?_)
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  · exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  · by_cases hij : (i : α) ≤ j
    · simpa [hij] using isClosed_le (continuous_apply i) (continuous_apply j)
    · simp [hij]

lemma mem_Cs_updateFinset_iff (s : Finset α) (x : α → ℝ) (y : s → ℝ) :
    updateFinset x s y ∈ Cs s ↔ y ∈ OPs s := by
  simp only [Cs, OPs, mem_ofPred_eq, updateFinset_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => by simpa using h1 i i.2, fun i j hij => by simpa using h2 i i.2 j j.2 hij⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => by simpa [hi] using h1 ⟨i, hi⟩,
      fun i hi j hj hij => by simpa [hi, hj] using h2 ⟨i, hi⟩ ⟨j, hj⟩ hij⟩

lemma vol_eq_lmarginal (s : Finset α) (x : α → ℝ) :
    volume (OPs s) = (∫⋯∫⁻_s, (Cs s).indicator 1) x := by
  rw [lmarginal]
  have : ∀ y : s → ℝ, (Cs s).indicator (1 : (α → ℝ) → ℝ≥0∞) (updateFinset x s y)
      = (OPs s).indicator 1 y := by
    intro y
    by_cases hy : y ∈ OPs s
    · rw [indicator_of_mem hy, indicator_of_mem ((mem_Cs_updateFinset_iff s x y).2 hy)]; rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt (mem_Cs_updateFinset_iff s x y).1 hy)]
  simp_rw [this]
  rw [lintegral_indicator_one (isClosed_OPs s).measurableSet]
  rfl

lemma OPs_subset_pi (s : Finset α) : OPs s ⊆ Set.pi univ (fun _ => Icc (0:ℝ) 1) :=
  fun f hf i _ => ⟨(hf.1 i).1, (hf.1 i).2⟩

lemma isCompact_OPs (s : Finset α) : IsCompact (OPs s) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_OPs s) (OPs_subset_pi s)

lemma volume_OPs_le_one (s : Finset α) : volume (OPs s) ≤ 1 := by
  calc volume (OPs s) ≤ volume (Set.pi univ (fun _ : s => Icc (0:ℝ) 1)) := measure_mono (OPs_subset_pi s)
    _ = 1 := by rw [volume_pi_pi]; simp

/-- `Q = α ∖ {x, y}`. -/
def sQ (xm ym : α) : Finset α := (Finset.univ.erase xm).erase ym

/-- Fibre of the two-parameter family over `p = (a, b)`. -/
def Kp (xm ym : α) (p : ℝ × ℝ) : Set (sQ xm ym → ℝ) :=
  {g | g ∈ OPs (sQ xm ym) ∧ (∀ u : sQ xm ym, xm < u → p.1 ≤ g u) ∧
    (∀ d : sQ xm ym, (d : α) < ym → g d ≤ p.2)}

/-- `Ṽ(a,b) = vol{λ ∈ O(Q) : λ_U ≥ a, λ_D ≤ b}`. -/
noncomputable def Vt (xm ym : α) (p : ℝ × ℝ) : ℝ≥0∞ := volume (Kp xm ym p)

/-- The total space. -/
def KK (xm ym : α) : Set ((ℝ × ℝ) × (sQ xm ym → ℝ)) := {q | q.2 ∈ Kp xm ym q.1}

lemma isClosed_KK (xm ym : α) : IsClosed (KK xm ym) := by
  have h1 : IsClosed {q : (ℝ × ℝ) × (sQ xm ym → ℝ) | q.2 ∈ OPs (sQ xm ym)} :=
    (isClosed_OPs _).preimage continuous_snd
  have h2 : IsClosed {q : (ℝ × ℝ) × (sQ xm ym → ℝ) | ∀ u : sQ xm ym, xm < u → q.1.1 ≤ q.2 u} := by
    have : {q : (ℝ × ℝ) × (sQ xm ym → ℝ) | ∀ u : sQ xm ym, xm < u → q.1.1 ≤ q.2 u} =
        ⋂ u : sQ xm ym, {q | xm < u → q.1.1 ≤ q.2 u} := by ext; simp
    rw [this]
    refine isClosed_iInter fun u => ?_
    have hc : Continuous fun q : (ℝ × ℝ) × (sQ xm ym → ℝ) => q.2 u :=
      (continuous_apply u).comp continuous_snd
    have hc' : Continuous fun q : (ℝ × ℝ) × (sQ xm ym → ℝ) => q.1.1 :=
      continuous_fst.comp continuous_fst
    by_cases h : xm < u
    · simpa [h] using isClosed_le hc' hc
    · simp [h]
  have h3 : IsClosed {q : (ℝ × ℝ) × (sQ xm ym → ℝ) | ∀ d : sQ xm ym, (d : α) < ym → q.2 d ≤ q.1.2} := by
    have : {q : (ℝ × ℝ) × (sQ xm ym → ℝ) | ∀ d : sQ xm ym, (d : α) < ym → q.2 d ≤ q.1.2} =
        ⋂ d : sQ xm ym, {q | (d : α) < ym → q.2 d ≤ q.1.2} := by ext; simp
    rw [this]
    refine isClosed_iInter fun d => ?_
    have hc : Continuous fun q : (ℝ × ℝ) × (sQ xm ym → ℝ) => q.2 d :=
      (continuous_apply d).comp continuous_snd
    have hc' : Continuous fun q : (ℝ × ℝ) × (sQ xm ym → ℝ) => q.1.2 :=
      continuous_snd.comp continuous_fst
    by_cases h : (d : α) < ym
    · simpa [h] using isClosed_le hc hc'
    · simp [h]
  have : KK xm ym = {q | q.2 ∈ OPs (sQ xm ym)} ∩
      {q | ∀ u : sQ xm ym, xm < u → q.1.1 ≤ q.2 u} ∩
      {q | ∀ d : sQ xm ym, (d : α) < ym → q.2 d ≤ q.1.2} := by
    ext q; simp only [KK, Kp, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  rw [this]
  exact (h1.inter h2).inter h3

lemma Vt_eq_lintegral (xm ym : α) (p : ℝ × ℝ) :
    Vt xm ym p = ∫⁻ g, (KK xm ym).indicator 1 (p, g) := by
  have hm : MeasurableSet (Kp xm ym p) :=
    ((isClosed_KK xm ym).preimage (continuous_const.prodMk continuous_id)).measurableSet
  rw [Vt, ← lintegral_indicator_one hm]
  rfl

lemma measurable_Vt (xm ym : α) : Measurable (Vt xm ym) := by
  have hm : Measurable fun q : (ℝ × ℝ) × (sQ xm ym → ℝ) => (KK xm ym).indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) q :=
    measurable_one.indicator (isClosed_KK xm ym).measurableSet
  have := hm.lintegral_prod_right' (ν := volume)
  have e : Vt xm ym = fun p => ∫⁻ g, (KK xm ym).indicator 1 (p, g) := funext (Vt_eq_lintegral xm ym)
  rw [e]
  exact this

lemma Kp_subset (xm ym : α) (p : ℝ × ℝ) : Kp xm ym p ⊆ OPs (sQ xm ym) := fun _ hg => hg.1

lemma Kp_zero_one (xm ym : α) : Kp xm ym (0, 1) = OPs (sQ xm ym) := by
  ext g
  exact ⟨fun hg => hg.1, fun hg => ⟨hg, fun u _ => (hg.1 u).1, fun d _ => (hg.1 d).2⟩⟩

lemma isCompact_Kp (xm ym : α) (p : ℝ × ℝ) : IsCompact (Kp xm ym p) := by
  have hc : IsClosed (Kp xm ym p) :=
    (isClosed_KK xm ym).preimage (continuous_const.prodMk continuous_id)
  exact (isCompact_OPs _).of_isClosed_subset hc (Kp_subset xm ym p)

lemma Kp_combo (xm ym : α) (p p' : ℝ × ℝ) {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (hs : θ + θ' = 1) :
    θ • Kp xm ym p + θ' • Kp xm ym p' ⊆ Kp xm ym (θ • p + θ' • p') := by
  rintro _ ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, rfl⟩
  obtain ⟨⟨hb, ho⟩, hu, hd⟩ := hg
  obtain ⟨⟨hb', ho'⟩, hu', hd'⟩ := hg'
  refine ⟨⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩, fun u hu0 => ?_, fun d hd0 => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hb i).1, (hb' i).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hb i).2, (hb' i).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [ho i j hij, ho' i j hij]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
    nlinarith [hu u hu0, hu' u hu0]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    nlinarith [hd d hd0, hd' d hd0]

lemma mem_sQ {xm ym i : α} : i ∈ sQ xm ym ↔ i ≠ xm ∧ i ≠ ym := by
  simp [sQ, and_comm]

lemma updF (g0 : α → ℝ) {s : Finset α} (y : s → ℝ) (i : s) : updateFinset g0 s y i = y i := by
  simp [updateFinset_def, i.2]

lemma xm_notMem {xm ym : α} : xm ∉ sQ xm ym := fun h => (mem_sQ.1 h).1 rfl
lemma ym_notMem {xm ym : α} : ym ∉ sQ xm ym := fun h => (mem_sQ.1 h).2 rfl

lemma erase_ym_eq {xm ym : α} (hxy : xm ≠ ym) : Finset.univ.erase ym = insert xm (sQ xm ym) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, mem_sQ]
  constructor
  · intro h
    by_cases hi : i = xm
    · exact Or.inl hi
    · exact Or.inr ⟨hi, h⟩
  · rintro (rfl | ⟨_, h⟩)
    · exact hxy
    · exact h

lemma erase_xm_eq {xm ym : α} (hxy : xm ≠ ym) : Finset.univ.erase xm = insert ym (sQ xm ym) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, mem_sQ]
  constructor
  · intro h
    by_cases hi : i = ym
    · exact Or.inr hi |>.symm.elim (fun h' => Or.inl h') (fun h' => Or.inr ⟨h, h'⟩)
    · exact Or.inr ⟨h, hi⟩
  · rintro (rfl | ⟨h, _⟩)
    · exact fun h' => hxy h'.symm
    · exact h

/-- Fibre over `x` (minimal) : `vol O(α − y) ≤ ∫₀¹ Ṽ(a,1) da`. -/
lemma fibre_x {xm ym : α} (hxy : xm ≠ ym) :
    volume (OPs (Finset.univ.erase ym)) ≤ ∫⁻ a in Icc (0:ℝ) 1, Vt xm ym (a, 1) := by
  rw [erase_ym_eq hxy]
  have hmeas : Measurable ((Cs (insert xm (sQ xm ym))).indicator (1 : (α → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (isClosed_Cs _).measurableSet
  rw [vol_eq_lmarginal _ (0 : α → ℝ), lmarginal_insert' _ hmeas xm_notMem, lmarginal]
  -- the bounding set in (Q → ℝ) × ℝ
  set S1 : Set ((sQ xm ym → ℝ) × ℝ) := {q | q.2 ∈ Icc (0:ℝ) 1 ∧ ((q.2, (1:ℝ)), q.1) ∈ KK xm ym}
    with hS1def
  have hS1 : MeasurableSet S1 := by
    have h1 : IsClosed {q : (sQ xm ym → ℝ) × ℝ | q.2 ∈ Icc (0:ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd
    have h2 : IsClosed {q : (sQ xm ym → ℝ) × ℝ | ((q.2, (1:ℝ)), q.1) ∈ KK xm ym} :=
      (isClosed_KK xm ym).preimage ((continuous_snd.prodMk continuous_const).prodMk continuous_fst)
    exact (h1.inter h2).measurableSet
  have hpt : ∀ (y : sQ xm ym → ℝ) (a : ℝ),
      (Cs (insert xm (sQ xm ym))).indicator 1
          (update (updateFinset (0 : α → ℝ) (sQ xm ym) y) xm a)
        ≤ S1.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, a) := by
    intro y a
    by_cases hm : update (updateFinset (0 : α → ℝ) (sQ xm ym) y) xm a ∈ Cs (insert xm (sQ xm ym))
    · obtain ⟨hb, ho⟩ := hm
      have vx : update (updateFinset (0 : α → ℝ) (sQ xm ym) y) xm a xm = a := update_self _ _ _
      have vi : ∀ i : sQ xm ym, update (updateFinset (0 : α → ℝ) (sQ xm ym) y) xm a i = y i := by
        intro i
        rw [update_of_ne (mem_sQ.1 i.2).1, updF]
      have hxin : xm ∈ insert xm (sQ xm ym) := Finset.mem_insert_self _ _
      have hiin : ∀ i : sQ xm ym, (i : α) ∈ insert xm (sQ xm ym) :=
        fun i => Finset.mem_insert_of_mem i.2
      have hmem : (y, a) ∈ S1 := by
        have ha := hb xm hxin
        rw [vx] at ha
        refine ⟨ha, ⟨fun i => ?_, fun i j hij => ?_⟩, fun u hu => ?_, fun d _ => ?_⟩
        · have := hb i (hiin i); rwa [vi] at this
        · have := ho i (hiin i) j (hiin j) hij; rwa [vi, vi] at this
        · have := ho xm hxin u (hiin u) hu.le; rwa [vx, vi] at this
        · have := (hb d (hiin d)).2; rwa [vi] at this
      rw [indicator_of_mem hmem]
      exact indicator_le (fun _ _ => le_rfl) _
    · rw [indicator_of_notMem hm]
      exact zero_le
  have hsw : uncurry (fun (y : sQ xm ym → ℝ) (a : ℝ) => S1.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, a))
      = S1.indicator 1 := by funext q; rfl
  refine (lintegral_mono fun y => lintegral_mono fun a => hpt y a).trans ?_
  rw [lintegral_lintegral_swap (f := fun (y : sQ xm ym → ℝ) (a : ℝ) => S1.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, a))
    (by rw [hsw]; exact (measurable_one.indicator hS1).aemeasurable),
    ← lintegral_indicator measurableSet_Icc]
  refine le_of_eq (lintegral_congr fun a => ?_)
  by_cases ha : a ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem ha, Vt_eq_lintegral]
    refine lintegral_congr fun y => ?_
    by_cases hy : ((a, (1:ℝ)), y) ∈ KK xm ym
    · rw [indicator_of_mem (show (y, a) ∈ S1 from ⟨ha, hy⟩), indicator_of_mem hy]; rfl
    · rw [indicator_of_notMem (show (y, a) ∉ S1 from fun h => hy h.2), indicator_of_notMem hy]
  · rw [indicator_of_notMem ha]
    refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
    exact Filter.Eventually.of_forall fun y =>
      indicator_of_notMem (show (y, a) ∉ S1 from fun h => ha h.1) _

/-- Fibre over `y` (maximal) : `vol O(α − x) ≤ ∫₀¹ Ṽ(0,b) db`. -/
lemma fibre_y {xm ym : α} (hxy : xm ≠ ym) :
    volume (OPs (Finset.univ.erase xm)) ≤ ∫⁻ b in Icc (0:ℝ) 1, Vt xm ym (0, b) := by
  rw [erase_xm_eq hxy]
  have hmeas : Measurable ((Cs (insert ym (sQ xm ym))).indicator (1 : (α → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (isClosed_Cs _).measurableSet
  rw [vol_eq_lmarginal _ (0 : α → ℝ), lmarginal_insert' _ hmeas ym_notMem, lmarginal]
  set S2 : Set ((sQ xm ym → ℝ) × ℝ) := {q | q.2 ∈ Icc (0:ℝ) 1 ∧ (((0:ℝ), q.2), q.1) ∈ KK xm ym}
    with hS2def
  have hS2 : MeasurableSet S2 := by
    have h1 : IsClosed {q : (sQ xm ym → ℝ) × ℝ | q.2 ∈ Icc (0:ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd
    have h2 : IsClosed {q : (sQ xm ym → ℝ) × ℝ | (((0:ℝ), q.2), q.1) ∈ KK xm ym} :=
      (isClosed_KK xm ym).preimage ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    exact (h1.inter h2).measurableSet
  have hpt : ∀ (y : sQ xm ym → ℝ) (b : ℝ),
      (Cs (insert ym (sQ xm ym))).indicator 1
          (update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b)
        ≤ S2.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, b) := by
    intro y b
    by_cases hm : update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b ∈ Cs (insert ym (sQ xm ym))
    · obtain ⟨hb, ho⟩ := hm
      have vy : update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b ym = b := update_self _ _ _
      have vi : ∀ i : sQ xm ym, update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b i = y i := by
        intro i
        rw [update_of_ne (mem_sQ.1 i.2).2, updF]
      have hyin : ym ∈ insert ym (sQ xm ym) := Finset.mem_insert_self _ _
      have hiin : ∀ i : sQ xm ym, (i : α) ∈ insert ym (sQ xm ym) :=
        fun i => Finset.mem_insert_of_mem i.2
      have hmem : (y, b) ∈ S2 := by
        have hb' := hb ym hyin
        rw [vy] at hb'
        refine ⟨hb', ⟨fun i => ?_, fun i j hij => ?_⟩, fun u _ => ?_, fun d hd => ?_⟩
        · have := hb i (hiin i); rwa [vi] at this
        · have := ho i (hiin i) j (hiin j) hij; rwa [vi, vi] at this
        · have := (hb u (hiin u)).1; rwa [vi] at this
        · have := ho d (hiin d) ym hyin hd.le; rwa [vy, vi] at this
      rw [indicator_of_mem hmem]
      exact indicator_le (fun _ _ => le_rfl) _
    · rw [indicator_of_notMem hm]
      exact zero_le
  have hsw : uncurry (fun (y : sQ xm ym → ℝ) (b : ℝ) =>
      S2.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, b)) = S2.indicator 1 := by funext q; rfl
  refine (lintegral_mono fun y => lintegral_mono fun b => hpt y b).trans ?_
  rw [lintegral_lintegral_swap (f := fun (y : sQ xm ym → ℝ) (b : ℝ) =>
      S2.indicator (1 : (sQ xm ym → ℝ) × ℝ → ℝ≥0∞) (y, b))
    (by rw [hsw]; exact (measurable_one.indicator hS2).aemeasurable),
    ← lintegral_indicator measurableSet_Icc]
  refine le_of_eq (lintegral_congr fun b => ?_)
  by_cases hb : b ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hb, Vt_eq_lintegral]
    refine lintegral_congr fun y => ?_
    by_cases hy : (((0:ℝ), b), y) ∈ KK xm ym
    · rw [indicator_of_mem (show (y, b) ∈ S2 from ⟨hb, hy⟩), indicator_of_mem hy]; rfl
    · rw [indicator_of_notMem (show (y, b) ∉ S2 from fun h => hy h.2), indicator_of_notMem hy]
  · rw [indicator_of_notMem hb]
    refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
    exact Filter.Eventually.of_forall fun y =>
      indicator_of_notMem (show (y, b) ∉ S2 from fun h => hb h.1) _

lemma univ_eq {xm ym : α} (hxy : xm ≠ ym) :
    (Finset.univ : Finset α) = insert xm (insert ym (sQ xm ym)) := by
  rw [← erase_xm_eq hxy, Finset.insert_erase (Finset.mem_univ _)]

/-- Both fibres : `∬_T Ṽ ≤ vol O(α)`. -/
lemma fibre_xy {xm ym : α} (hxy : xm ≠ ym) (hmin : ∀ p : α, ¬ p < xm) (hmax : ∀ p : α, ¬ ym < p) :
    ∫⁻ p in T, Vt xm ym p ≤ volume (OPs (Finset.univ : Finset α)) := by
  rw [univ_eq hxy]
  set F := (Cs (insert xm (insert ym (sQ xm ym)))).indicator (1 : (α → ℝ) → ℝ≥0∞) with hFdef
  have hmeas : Measurable F := measurable_one.indicator (isClosed_Cs _).measurableSet
  have hxn : xm ∉ insert ym (sQ xm ym) := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact hxy h
    · exact xm_notMem h
  have hmeas2 : Measurable fun g : α → ℝ => ∫⁻ a, F (update g xm a) :=
    (hmeas.comp measurable_update').lintegral_prod_right'
  rw [vol_eq_lmarginal _ (0 : α → ℝ), lmarginal_insert' _ hmeas hxn,
    lmarginal_insert' _ hmeas2 ym_notMem, lmarginal]
  set S3 : Set ((ℝ × ℝ) × (sQ xm ym → ℝ)) := {q | q.1 ∈ T ∧ q ∈ KK xm ym} with hS3def
  have hT : IsClosed T := by
    have : T = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 ≤ p.2} ∩ {p | p.2 ≤ 1} := by
      ext p; simp [T, and_assoc]
    rw [this]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_snd)).inter (isClosed_le continuous_snd continuous_const)
  have hS3 : MeasurableSet S3 :=
    ((hT.preimage continuous_fst).inter (isClosed_KK xm ym)).measurableSet
  -- pointwise comparison
  have hpt : ∀ (y : sQ xm ym → ℝ) (a b : ℝ),
      S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) ((a, b), y)
        ≤ F (update (update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b) xm a) := by
    intro y a b
    by_cases hq : ((a, b), y) ∈ S3
    · obtain ⟨⟨ha0, hab, hb1⟩, ⟨hb, ho⟩, hU, hD⟩ := hq
      set f := update (update (updateFinset (0 : α → ℝ) (sQ xm ym) y) ym b) xm a with hf
      have vx : f xm = a := update_self _ _ _
      have vy : f ym = b := by rw [hf, update_of_ne (Ne.symm hxy), update_self]
      have vi : ∀ (i : α) (hi : i ∈ sQ xm ym), f i = y ⟨i, hi⟩ := by
        intro i hi
        rw [hf, update_of_ne (mem_sQ.1 hi).1, update_of_ne (mem_sQ.1 hi).2]
        exact updF _ y ⟨i, hi⟩
      have hmem : f ∈ Cs (insert xm (insert ym (sQ xm ym))) := by
        refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [vx]; exact ⟨ha0, hab.trans hb1⟩
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [vy]; exact ⟨ha0.trans hab, hb1⟩
          · rw [vi i hi]; exact hb ⟨i, hi⟩
        · rcases Finset.mem_insert.1 hi with rfl | hi <;>
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact le_rfl
          · rcases Finset.mem_insert.1 hj with rfl | hj
            · rw [vx, vy]; exact hab
            · rw [vx, vi j hj]
              exact hU ⟨j, hj⟩ (lt_of_le_of_ne hij (fun h => (mem_sQ.1 hj).1 h.symm))
          · rcases Finset.mem_insert.1 hi with rfl | hi
            · exact absurd (lt_of_le_of_ne hij (Ne.symm hxy)) (hmin _)
            · exact absurd (lt_of_le_of_ne hij (mem_sQ.1 hi).1) (hmin _)
          · rcases Finset.mem_insert.1 hi with rfl | hi <;>
            rcases Finset.mem_insert.1 hj with rfl | hj
            · exact le_rfl
            · exact absurd (lt_of_le_of_ne hij (fun h => (mem_sQ.1 hj).2 h.symm)) (hmax _)
            · rw [vi i hi, vy]
              exact hD ⟨i, hi⟩ (lt_of_le_of_ne hij (mem_sQ.1 hi).2)
            · rw [vi i hi, vi j hj]; exact ho ⟨i, hi⟩ ⟨j, hj⟩ hij
      rw [indicator_of_mem (show ((a, b), y) ∈ S3 from ⟨⟨ha0, hab, hb1⟩, ⟨hb, ho⟩, hU, hD⟩)]
      rw [hFdef, indicator_of_mem hmem]; exact le_of_eq rfl
    · rw [indicator_of_notMem hq]
      exact zero_le
  have hS3m : Measurable (S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator hS3
  have step1 : ∫⁻ p in T, Vt xm ym p = ∫⁻ y, ∫⁻ p : ℝ × ℝ,
      S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) (p, y) ∂volume
        ∂Measure.pi (fun _ => volume) := by
    rw [← lintegral_indicator hT.measurableSet]
    have e : ∀ p : ℝ × ℝ, T.indicator (Vt xm ym) p = ∫⁻ y,
        S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) (p, y) ∂Measure.pi (fun _ => volume) := by
      intro p
      by_cases hp : p ∈ T
      · rw [indicator_of_mem hp, Vt_eq_lintegral]
        refine lintegral_congr fun y => ?_
        by_cases hy : (p, y) ∈ KK xm ym
        · rw [indicator_of_mem hy, indicator_of_mem (show (p, y) ∈ S3 from ⟨hp, hy⟩)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (show (p, y) ∉ S3 from fun h => hy h.2)]
      · rw [indicator_of_notMem hp]
        symm
        refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans rfl
        exact Filter.Eventually.of_forall fun y =>
          indicator_of_notMem (show (p, y) ∉ S3 from fun h => hp h.1) _
    simp_rw [e]
    refine lintegral_lintegral_swap ?_
    have : uncurry (fun (p : ℝ × ℝ) (y : sQ xm ym → ℝ) =>
        S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) (p, y)) = S3.indicator 1 := by
      funext q; rfl
    rw [this]; exact hS3m.aemeasurable
  rw [step1]
  refine lintegral_mono fun y => ?_
  have hmy : Measurable fun p : ℝ × ℝ =>
      S3.indicator (1 : (ℝ × ℝ) × (sQ xm ym → ℝ) → ℝ≥0∞) (p, y) :=
    hS3m.comp (measurable_id.prodMk measurable_const)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmy.aemeasurable]
  exact lintegral_mono fun b => lintegral_mono fun a => hpt y a b

end CP
