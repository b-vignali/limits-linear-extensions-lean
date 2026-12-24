module

public import BL.Bridge

/-!
# Conjecture 7.7 of Brightwell and Luczak
-/

@[expose] public section

open MeasureTheory Set Filter Topology BoundedContinuousFunction

namespace BL

open Classical

/-! ### Topology of `Om` -/

instance : TopologicalSpace.MetrizableSpace Om :=
  haveI : T3Space Om :=
    inferInstanceAs (T3Space {p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) // IsSuborder p.2})
  haveI : SecondCountableTopology Om :=
    (Topology.IsInducing.subtypeVal (t := {p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) |
      IsSuborder p.2})).secondCountableTopology
  TopologicalSpace.metrizableSpace_of_t3_secondCountable Om

lemma cont_lab (i : ℕ) : Continuous fun ω : Om => ω.lab i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)

lemma cont_rel (i j : ℕ) : Continuous fun ω : Om => ω.rel i j :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

lemma cont_res (j : ℕ) : Continuous fun ω : Om => ω.res j :=
  continuous_pi fun a => continuous_pi fun b => cont_rel a b

lemma cont_mk {Z : Type*} [TopologicalSpace Z] {g : Z → Om} (h1 : ∀ i, Continuous fun z => (g z).lab i)
    (h2 : ∀ i j, Continuous fun z => (g z).rel i j) : Continuous g :=
  Continuous.subtype_mk (f := fun z => (g z).1)
    ((continuous_pi h1).prodMk (continuous_pi fun i => continuous_pi fun j => h2 i j)) fun z => (g z).2

lemma cont_wd {k : ℕ} (u : Fin k → ℕ) : Continuous fun ω : Om => wd ω u := by
  refine cont_mk (fun i => ?_) fun i j => ?_
  · by_cases h : i < k
    · simpa [wd, Om.lab, h] using cont_lab (u ⟨i, h⟩)
    · simpa [wd, Om.lab, h] using continuous_const
  · by_cases h : i < j ∧ j < k
    · simpa [wd, Om.rel, h] using cont_rel (u ⟨i, h.1.trans h.2⟩) (u ⟨j, h.2⟩)
    · simp only [wd, Om.rel, dite_eq_right h]; exact continuous_const

lemma cont_tr (k : ℕ) : Continuous (tr k) := by
  refine cont_mk (fun i => ?_) fun i j => ?_
  · by_cases h : i < k
    · simpa [tr, Om.lab, h] using cont_lab i
    · simpa [tr, Om.lab, h] using continuous_const
  · by_cases h : j < k
    · simpa [tr, Om.rel, h] using cont_rel i j
    · simpa [tr, Om.rel, h] using continuous_const

lemma tr_tendsto (ω : Om) : Tendsto (fun k => tr k ω) atTop (𝓝 ω) := by
  refine tendsto_subtype_rng.2 ?_
  rw [nhds_prod_eq]
  refine Tendsto.prodMk (tendsto_pi_nhds.2 fun i => ?_)
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with k hk
    exact (ite_eq_left hk).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with k hk
    change ω.rel i j = (decide (j < k) && ω.rel i j)
    simp [hk]

lemma cont_X {f : Om → ℝ} (hf : Continuous f) (k j : ℕ) (hk : k ≤ j) : Continuous (X f k j hk) := by
  rw [continuous_iff_continuousAt]
  intro ω
  set r := ω.res j
  have hU : {ω' : Om | ω'.res j = r} ∈ 𝓝 ω :=
    ((isOpen_discrete {r}).preimage (cont_res j)).mem_nhds rfl
  have hg : Continuous fun ω' : Om =>
      (∑ s ∈ linExts j r, f (wd ω' fun a : Fin k => (s (Fin.castLE hk a) : ℕ))) /
        ((linExts j r).card : ℝ) :=
    (continuous_finsetSum _ fun s _ => hf.comp (cont_wd _)).div_const _
  refine hg.continuousAt.congr ?_
  filter_upwards [hU] with ω' h
  have h : ω'.res j = r := h
  simp only [X, h]

lemma X_bound {f : Om → ℝ} {C : ℝ} (hf : ∀ ω, |f ω| ≤ C) (k j : ℕ) (hk : k ≤ j) (ω : Om) :
    |X f k j hk ω| ≤ C := by
  unfold X
  have hp := card_pos ω j
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ => hf _).trans ?_)
  simp [mul_comm]

/-! ### The invariant measures -/

section Inv

variable {μ : Measure Om}

/-- The reordered relation. -/
def rs' {j : ℕ} (r : Fin j → Fin j → Bool) (s : Equiv.Perm (Fin j)) : Fin j → Fin j → Bool :=
  fun a b => r (s a) (s b)

/-- The first `j` labels. -/
def lb (j : ℕ) (ω : Om) : Fin j → unitInterval := fun a => ω.lab a

lemma cont_lb (j : ℕ) : Continuous (lb j) := continuous_pi fun a => cont_lab a

lemma meas_res (j : ℕ) (r : Fin j → Fin j → Bool) : MeasurableSet {ω : Om | ω.res j = r} :=
  ((isOpen_discrete {r}).preimage (cont_res j)).measurableSet

lemma res_sub (ω : Om) (j : ℕ) : IsFinSuborder j (ω.res j) :=
  ⟨fun _ _ h => ω.2.1 _ _ h, fun _ _ _ h1 h2 => ω.2.2 _ _ _ h1 h2⟩

/-- Law of the labels on a given order pattern. -/
noncomputable def law (μ : Measure Om) (j : ℕ) (r : Fin j → Fin j → Bool) :
    Measure (Fin j → unitInterval) := (μ.restrict {ω | ω.res j = r}).map (lb j)

lemma law_pi {j : ℕ} (r : Fin j → Fin j → Bool) {B : Fin j → Set unitInterval}
    (hB : ∀ a, MeasurableSet (B a)) : law μ j r (univ.pi B) = μ (basicEvent j B r) := by
  rw [law, Measure.map_apply (cont_lb j).measurable (MeasurableSet.univ_pi hB),
    Measure.restrict_apply ((cont_lb j).measurable (MeasurableSet.univ_pi hB))]
  congr 1
  ext ω
  simp [basicEvent, lb]

instance [IsFiniteMeasure μ] (j : ℕ) (r : Fin j → Fin j → Bool) : IsFiniteMeasure (law μ j r) := by
  unfold law; infer_instance

/-- Condition (4) at level `k` only. -/
def OIAt (μ : Measure Om) (k : ℕ) : Prop :=
  ∀ (B : Fin k → Set unitInterval) (r : Fin k → Fin k → Bool) (s : Equiv.Perm (Fin k)),
    (∀ a, MeasurableSet (B a)) → IsFinSuborder k r → IsLinExt k r s →
      μ (basicEvent k B r) = μ (basicEvent k (fun a => B (s a)) (fun a b => r (s a) (s b)))

lemma law_inv [IsFiniteMeasure μ] {j : ℕ} (hμ : OIAt μ j) {r : Fin j → Fin j → Bool}
    (hr : IsFinSuborder j r) {s : Equiv.Perm (Fin j)} (hs : IsLinExt j r s) :
    (law μ j r).map (fun x => x ∘ s) = law μ j (rs' r s) := by
  have hm : Measurable fun x : Fin j → unitInterval => x ∘ s :=
    Measurable.of_eval fun a => measurable_pi_apply (s a)
  have hpi : ∀ B : Fin j → Set unitInterval, (∀ a, MeasurableSet (B a)) →
      (law μ j r).map (fun x => x ∘ s) (univ.pi B) = law μ j (rs' r s) (univ.pi B) := by
    intro B hB
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hB)]
    have : (fun x : Fin j → unitInterval => x ∘ s) ⁻¹' univ.pi B
        = univ.pi fun a => B (s.symm a) := by
      ext x
      simp only [mem_preimage, mem_univ_pi, Function.comp]
      exact ⟨fun h a => by simpa using h (s.symm a), fun h a => by simpa using h (s a)⟩
    rw [this, law_pi r fun a => hB _, law_pi _ hB, hμ _ r s (fun a => hB _) hr hs]
    simp only [Equiv.symm_apply_apply]
    rfl
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩
    exact hpi B fun a => hB a (mem_univ a)
  · have := hpi (fun _ => univ) fun _ => MeasurableSet.univ
    simpa using this

/-- Outcome with given first labels and order pattern. -/
def mkO {j : ℕ} (r : Fin j → Fin j → Bool) (hr : IsFinSuborder j r) (x : Fin j → unitInterval) : Om :=
  ⟨(fun i => if h : i < j then x ⟨i, h⟩ else 0,
    fun a b => if h : a < j ∧ b < j then r ⟨a, h.1⟩ ⟨b, h.2⟩ else false), by
    constructor
    · intro a b h
      simp only at h
      split_ifs at h with h'
      exact hr.1 _ _ h
    · intro a b c h1 h2
      simp only at h1 h2 ⊢
      split_ifs at h1 h2 with h3 h4
      rw [dite_eq_left ⟨h3.1, h4.2⟩]
      exact hr.2 _ _ _ h1 h2⟩

lemma cont_mkO {j : ℕ} (r : Fin j → Fin j → Bool) (hr : IsFinSuborder j r) : Continuous (mkO r hr) := by
  refine cont_mk (fun i => ?_) fun _ _ => continuous_const
  by_cases h : i < j
  · simpa [mkO, Om.lab, h] using continuous_apply (⟨i, h⟩ : Fin j)
  · simpa [mkO, Om.lab, h] using continuous_const

/-- Reading the word `s` on `{res = r}` depends only on the labels. -/
lemma wd_eq {k j : ℕ} (hk : k ≤ j) {r : Fin j → Fin j → Bool} (hr : IsFinSuborder j r)
    {ω : Om} (hω : ω.res j = r) (s : Equiv.Perm (Fin j)) :
    (wd ω fun a : Fin k => (s (Fin.castLE hk a) : ℕ)) =
      wd (mkO r hr (lb j ω)) fun a : Fin k => (s (Fin.castLE hk a) : ℕ) := by
  apply Om.ext'
  · intro i
    by_cases h : i < k
    · simp [wd, Om.lab, h, mkO, lb]
    · simp [wd, Om.lab, h]
  · intro a b
    by_cases h : a < b ∧ b < k
    · simp only [wd, Om.rel, dite_eq_left h, mkO]
      rw [dite_eq_left ⟨Fin.is_lt _, Fin.is_lt _⟩, ← hω]; rfl
    · simp only [wd, Om.rel, dite_eq_right h]

lemma wd_perm {k j : ℕ} (hk : k ≤ j) {r : Fin j → Fin j → Bool} (hr : IsFinSuborder j r)
    (s : Equiv.Perm (Fin j)) (hr' : IsFinSuborder j (rs' r s)) (x : Fin j → unitInterval) :
    (wd (mkO r hr x) fun a : Fin k => (s (Fin.castLE hk a) : ℕ)) =
      wd (mkO (rs' r s) hr' (x ∘ s)) fun a : Fin k => ((1 : Equiv.Perm (Fin j)) (Fin.castLE hk a) : ℕ) := by
  apply Om.ext'
  · intro i
    by_cases h : i < k
    · simp [wd, Om.lab, h, mkO, h.trans_le hk]
    · simp [wd, Om.lab, h]
  · intro a b
    by_cases h : a < b ∧ b < k
    · simp only [wd, Om.rel, dite_eq_left h, mkO]
      rw [dite_eq_left ⟨Fin.is_lt _, Fin.is_lt _⟩, dite_eq_left ⟨Fin.is_lt _, Fin.is_lt _⟩]; rfl
    · simp only [wd, Om.rel, dite_eq_right h]

lemma rs'_sub {j : ℕ} {r : Fin j → Fin j → Bool} (hr : IsFinSuborder j r) {s : Equiv.Perm (Fin j)}
    (hs : IsLinExt j r s) : IsFinSuborder j (rs' r s) :=
  ⟨fun a b h => hs a b h, fun _ _ _ h1 h2 => hr.2 _ _ _ h1 h2⟩

lemma piece [IsFiniteMeasure μ] {k j : ℕ} (hμ : OIAt μ j) {f : Om → ℝ} (hf : Continuous f)
    (hk : k ≤ j) {r : Fin j → Fin j → Bool} (hr : IsFinSuborder j r) {s : Equiv.Perm (Fin j)}
    (hs : IsLinExt j r s) :
    ∫ ω in {ω | ω.res j = r}, f (wd ω fun a : Fin k => (s (Fin.castLE hk a) : ℕ)) ∂μ =
      ∫ ω in {ω | ω.res j = rs' r s},
        f (wd ω fun a : Fin k => ((1 : Equiv.Perm (Fin j)) (Fin.castLE hk a) : ℕ)) ∂μ := by
  have hr' := rs'_sub hr hs
  have gen : ∀ (r : Fin j → Fin j → Bool) (hr : IsFinSuborder j r) (s : Equiv.Perm (Fin j)),
      ∫ ω in {ω | ω.res j = r}, f (wd ω fun a : Fin k => (s (Fin.castLE hk a) : ℕ)) ∂μ =
        ∫ x, f (wd (mkO r hr x) fun a : Fin k => (s (Fin.castLE hk a) : ℕ)) ∂(law μ j r) := by
    intro r hr s
    have hc : Continuous fun x => f (wd (mkO r hr x) fun a : Fin k => (s (Fin.castLE hk a) : ℕ)) :=
      hf.comp ((cont_wd fun a : Fin k => (s (Fin.castLE hk a) : ℕ)).comp (cont_mkO r hr))
    rw [law, integral_map (cont_lb j).measurable.aemeasurable hc.aestronglyMeasurable]
    refine setIntegral_congr_fun (meas_res j r) fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω
    simp only [wd_eq hk hr hω s]
  rw [gen r hr s, gen _ hr' 1, ← law_inv hμ hr hs]
  have hm : Measurable fun x : Fin j → unitInterval => x ∘ s :=
    Measurable.of_eval fun a => measurable_pi_apply (s a)
  have hc : Continuous fun x => f (wd (mkO (rs' r s) hr' x) fun a : Fin k =>
      ((1 : Equiv.Perm (Fin j)) (Fin.castLE hk a) : ℕ)) :=
    hf.comp ((cont_wd fun a : Fin k => ((1 : Equiv.Perm (Fin j)) (Fin.castLE hk a) : ℕ)).comp
      (cont_mkO _ hr'))
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [wd_perm hk hr s hr']

lemma rs'_inv {j : ℕ} (r : Fin j → Fin j → Bool) (s : Equiv.Perm (Fin j)) :
    rs' (rs' r s) s⁻¹ = r := by
  funext a b; simp [rs']

lemma rs'_inv' {j : ℕ} (r : Fin j → Fin j → Bool) (s : Equiv.Perm (Fin j)) :
    rs' (rs' r s⁻¹) s = r := by
  funext a b; simp [rs']

lemma inv_mem {j : ℕ} {r : Fin j → Fin j → Bool} (hr : IsFinSuborder j r) (s : Equiv.Perm (Fin j)) :
    s⁻¹ ∈ linExts j (rs' r s) := by
  refine mem_linExts.2 fun a b h => hr.1 a b ?_
  simpa [rs'] using h

lemma card_rs' {j : ℕ} (r : Fin j → Fin j → Bool) (s : Equiv.Perm (Fin j)) :
    (linExts j (rs' r s)).card = (linExts j r).card := by
  refine Finset.card_bij (fun t _ => s * t) (fun t ht => ?_) (fun t _ t' _ h => mul_left_cancel h)
    fun t ht => ⟨s⁻¹ * t, ?_, by group⟩
  · exact mem_linExts.2 fun a b h => mem_linExts.1 ht a b (by simpa [rs'] using h)
  · exact mem_linExts.2 fun a b h => mem_linExts.1 ht a b (by simpa [rs'] using h)

lemma sum_pattern [IsFiniteMeasure μ] (j : ℕ) {g : Om → ℝ} (hg : Integrable g μ) :
    ∫ ω, g ω ∂μ = ∑ r ∈ Finset.univ.filter (IsFinSuborder j), ∫ ω in {ω | ω.res j = r}, g ω ∂μ := by
  have : ∀ ω, g ω = ∑ r ∈ Finset.univ.filter (IsFinSuborder j),
      ({ω : Om | ω.res j = r}).indicator g ω := by
    intro ω
    rw [Finset.sum_eq_single (ω.res j)]
    · rw [indicator_of_mem]; rfl
    · intro r _ hr
      exact indicator_of_notMem (fun h => hr (Eq.symm h)) _
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, res_sub ω j⟩) h
  rw [integral_congr_ae (Eventually.of_forall this),
    integral_finsetSum _ fun r _ => hg.indicator (meas_res j r)]
  exact Finset.sum_congr rfl fun r _ => integral_indicator (meas_res j r)

/-- Reading the identity word is truncation. -/
lemma wd_one {k j : ℕ} (hk : k ≤ j) (ω : Om) :
    (wd ω fun a : Fin k => ((1 : Equiv.Perm (Fin j)) (Fin.castLE hk a) : ℕ)) = tr k ω := by
  apply Om.ext'
  · intro i
    by_cases h : i < k <;> simp [wd, tr, Om.lab, h]
  · intro a b
    have hsub := ω.2.1 a b
    simp only [tr, wd, Om.rel]
    by_cases h : a < b ∧ b < k
    · rw [dite_eq_left h]; simp [h.2]
    · rw [dite_eq_right h]
      by_contra hc
      have hc := (Bool.eq_true_of_not_eq_false (Ne.symm hc))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact h ⟨hsub hc.2, hc.1⟩

/-- If `μ` satisfies condition (4) at level `j`, averaging over the linear extensions of the first
`j` elements does not change integrals. -/
theorem integral_X [IsFiniteMeasure μ] {k j : ℕ} (hμ : OIAt μ j) {f : Om → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) (hk : k ≤ j) :
    ∫ ω, X f k j hk ω ∂μ = ∫ ω, f (tr k ω) ∂μ := by
  have hint : ∀ g : Om → ℝ, Continuous g → (∀ ω, |g ω| ≤ C) → Integrable g μ := fun g hg h =>
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall h)
  rw [sum_pattern j (hint _ (cont_X hf k j hk) (X_bound hC k j hk)),
    sum_pattern j (g := fun ω => f (tr k ω)) (hint _ (hf.comp (cont_tr k)) fun ω => hC _)]
  set P := Finset.univ.filter (IsFinSuborder j)
  set I : (Fin j → Fin j → Bool) → ℝ := fun r => ∫ ω in {ω | ω.res j = r}, f (tr k ω) ∂μ
  have h1 : ∀ r ∈ P, ∫ ω in {ω | ω.res j = r}, X f k j hk ω ∂μ =
      ∑ s ∈ linExts j r, I (rs' r s) / (linExts j r).card := by
    intro r hr
    have hr := (Finset.mem_filter.1 hr).2
    have e : ∫ ω in {ω | ω.res j = r}, X f k j hk ω ∂μ = ∫ ω in {ω | ω.res j = r},
        (∑ s ∈ linExts j r, f (wd ω fun a : Fin k => (s (Fin.castLE hk a) : ℕ))) /
          ((linExts j r).card : ℝ) ∂μ := by
      refine setIntegral_congr_fun (meas_res j r) fun ω hω => ?_
      simp only [mem_ofPred_eq] at hω
      simp only [X, hω]
    have hi : ∀ s ∈ linExts j r, Integrable
        (fun ω => f (wd ω fun a : Fin k => (s (Fin.castLE hk a) : ℕ)))
        (μ.restrict {ω | ω.res j = r}) := fun s _ =>
      (hint _ (hf.comp (cont_wd _)) fun ω => hC _).integrableOn
    rw [e, integral_div, integral_finsetSum _ hi, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [piece hμ hf hk hr (mem_linExts.1 hs)]
    simp only [wd_one hk, I]
  have h2 : ∀ r ∈ P, I r = ∑ s ∈ linExts j r, I r / (linExts j r).card := by
    intro r hr
    have hr := (Finset.mem_filter.1 hr).2
    have : (0 : ℝ) < (linExts j r).card := by
      exact_mod_cast Finset.card_pos.2 ⟨1, mem_linExts.2 fun a b h => hr.1 a b h⟩
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨rs' p.1 p.2, p.2⁻¹⟩) (fun p _ => ⟨rs' p.1 p.2, p.2⁻¹⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ h
    obtain ⟨hr, hs⟩ := Finset.mem_sigma.1 h
    have hr := (Finset.mem_filter.1 hr).2
    exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rs'_sub hr (mem_linExts.1 hs)⟩,
      inv_mem hr s⟩
  · rintro ⟨r, s⟩ h
    obtain ⟨hr, hs⟩ := Finset.mem_sigma.1 h
    have hr := (Finset.mem_filter.1 hr).2
    exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rs'_sub hr (mem_linExts.1 hs)⟩,
      inv_mem hr s⟩
  · rintro ⟨r, s⟩ _
    simp only [rs'_inv, inv_inv]
  · rintro ⟨r, s⟩ _
    simp only [rs'_inv, inv_inv]
  · rintro ⟨r, s⟩ _
    simp only [card_rs']

end Inv

/-! ### Passage to the limit -/

/-- If the laws `ν^{n_i}(ω_i)` converge to `μ` and `n_i → ∞`, the averages `X` are nearly constant
under `μ`. No relation between the `ω_i` is assumed. -/
theorem conc_mu {ν : ℕ → ℕ} {w : ℕ → Om} {μ : ProbabilityMeasure Om} (hν : Tendsto ν atTop atTop)
    (hω : Tendsto (fun i => nu (ν i) (w i)) atTop (𝓝 μ)) {f : Om → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (hk : k ≤ j),
      ∫ ω', |X f k j hk ω' - ∫ ω'', X f k j hk ω'' ∂(μ : Measure Om)| ∂(μ : Measure Om) ≤ 2 * ε := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (w 0))
  obtain ⟨l, hl⟩ := conc_nu hC k hC0 hε fun l => (cont_X hf _ _ _).stronglyMeasurable
  have hl := hl l le_rfl
  refine ⟨k + l, Nat.le_add_right k l, ?_⟩
  set Y := X f k (k + l) (Nat.le_add_right k l)
  have hYc : Continuous Y := cont_X hf _ _ _
  have hYb : ∀ ω, |Y ω| ≤ C := X_bound hC _ _ _
  set m := ∫ ω'', Y ω'' ∂(μ : Measure Om)
  have hlim : ∀ (g : Om → ℝ) (hg : Continuous g) (B : ℝ) (hB : ∀ ω, |g ω| ≤ B),
      Tendsto (fun n => ∫ ω', g ω' ∂(nuMeasure (ν n) (w n))) atTop (𝓝 (∫ ω', g ω' ∂(μ : Measure Om))) := by
    intro g hg B hB
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hω
      (BoundedContinuousFunction.ofNormedAddCommGroup g hg B hB)
  have hm : |m| ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := (μ : Measure Om)) (f := Y) (C := C)
      (Eventually.of_forall hYb)
    simpa using this
  have hZ : ∀ c : ℝ, |c| ≤ C → ∀ ω, |(|Y ω - c|)| ≤ 2 * C := fun c hc ω => by
    rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hYb ω])
  have t1 := hlim (fun ω' => |Y ω' - m|) (hYc.sub continuous_const).abs (2 * C) (hZ m hm)
  have t2 := hlim Y hYc C hYb
  have t3 : Tendsto (fun n => 2 * ε + |∫ ω', Y ω' ∂(nuMeasure (ν n) (w n)) - m|) atTop (𝓝 (2 * ε)) := by
    have h := ((t2.sub_const m).abs).const_add (2 * ε)
    rwa [show 2 * ε + |∫ ω', Y ω' ∂(μ : Measure Om) - m| = 2 * ε by simp [m]] at h
  refine le_of_tendsto_of_tendsto t1 t3 ?_
  filter_upwards [hν.eventually_ge_atTop (k + l)] with n hn
  obtain ⟨c, hc, hi⟩ := hl (w n) (ν n) hn
  have hint : ∀ g : Om → ℝ, Continuous g → ∀ B : ℝ, (∀ ω, |g ω| ≤ B) →
      Integrable g (nuMeasure (ν n) (w n)) := fun g hg B h =>
    Integrable.of_bound hg.aestronglyMeasurable B (Eventually.of_forall h)
  set q := ∫ ω', Y ω' ∂(nuMeasure (ν n) (w n))
  have hq : |c - q| ≤ ε := by
    have : q - c = ∫ ω', (Y ω' - c) ∂(nuMeasure (ν n) (w n)) := by
      rw [integral_sub (hint Y hYc C hYb) (integrable_const c)]; simp [q]
    rw [abs_sub_comm, this]
    exact (abs_integral_le_integral_abs).trans hi
  have hI1 : Integrable (fun ω' => |Y ω' - c|) (nuMeasure (ν n) (w n)) :=
    hint _ (hYc.sub continuous_const).abs (2 * C) (hZ c hc)
  calc ∫ ω', |Y ω' - m| ∂(nuMeasure (ν n) (w n))
      ≤ ∫ ω', (|Y ω' - c| + (|c - q| + |q - m|)) ∂(nuMeasure (ν n) (w n)) := by
        refine integral_mono (hint _ (hYc.sub continuous_const).abs (2 * C) (hZ m hm))
          (hI1.add (integrable_const _)) fun ω' => ?_
        have h1 := abs_add_le (Y ω' - c) ((c - q) + (q - m))
        have h2 := abs_add_le (c - q) (q - m)
        have h3 : Y ω' - c + (c - q + (q - m)) = Y ω' - m := by ring
        rw [h3] at h1
        simp only
        linarith
    _ = ∫ ω', |Y ω' - c| ∂(nuMeasure (ν n) (w n)) + (|c - q| + |q - m|) := by
        rw [integral_add hI1 (integrable_const _)]; simp
    _ ≤ 2 * ε + |q - m| := by linarith

/-- Two laws are equal if they agree on functions of the first `k` entries, for `k` large. -/
lemma eq_of_tr {μ₁ μ : ProbabilityMeasure Om} {k₀ : ℕ} (key : ∀ f : Om → ℝ, Continuous f → ∀ C : ℝ,
    (∀ ω, |f ω| ≤ C) → ∀ k ≥ k₀,
      ∫ ω, f (tr k ω) ∂(μ₁ : Measure Om) = ∫ ω, f (tr k ω) ∂(μ : Measure Om)) : μ₁ = μ := by
  apply Subtype.ext
  have i1 : IsFiniteMeasure (μ₁ : Measure Om) := inferInstance
  have i2 : IsFiniteMeasure (μ : Measure Om) := inferInstance
  refine @ext_of_forall_integral_eq_of_IsFiniteMeasure _ _ _ _ _ _ _ i1 i2 fun f => ?_
  have hb : ∀ ω, |f ω| ≤ ‖f‖ := fun ω => f.norm_coe_le_norm ω
  have lim : ∀ ν : Measure Om, IsFiniteMeasure ν →
      Tendsto (fun k => ∫ ω, f (tr k ω) ∂ν) atTop (𝓝 (∫ ω, f ω ∂ν)) := fun ν _ =>
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (f.continuous.comp (cont_tr k)).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun ω => hb _)
      (Eventually.of_forall fun ω => (f.continuous.tendsto ω).comp (tr_tendsto ω))
  refine tendsto_nhds_unique (lim _ i1) ((lim _ i2).congr' ?_)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  exact (key f f.continuous _ hb k hk).symm

lemma half {μ μ₁ μ₂ : ProbabilityMeasure Om} (hμ : OrderInvariant (μ : Measure Om))
    (h₁ : OrderInvariant (μ₁ : Measure Om)) {ν : ℕ → ℕ} {w : ℕ → Om} (hν : Tendsto ν atTop atTop)
    (hω : Tendsto (fun i => nu (ν i) (w i)) atTop (𝓝 μ)) {a b : NNReal} (ha : 0 < a)
    (he : (μ : Measure Om) = a • (μ₁ : Measure Om) + b • (μ₂ : Measure Om)) : μ₁ = μ := by
  have key : ∀ f : Om → ℝ, Continuous f → ∀ C : ℝ, (∀ ω, |f ω| ≤ C) → ∀ k,
      ∫ ω, f (tr k ω) ∂(μ₁ : Measure Om) = ∫ ω, f (tr k ω) ∂(μ : Measure Om) := by
    intro f hf C hC k
    rw [← sub_eq_zero, ← abs_nonpos_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ha' : (0 : ℝ) < a := ha
    obtain ⟨j, hk, hj⟩ := conc_mu hν hω hf hC k (ε := a * ε / 2) (by positivity)
    rw [integral_X (hμ j) hf hC hk] at hj
    rw [← integral_X (h₁ j) hf hC hk]
    set Y := X f k j hk
    set m := ∫ ω, f (tr k ω) ∂(μ : Measure Om)
    have hYc : Continuous Y := cont_X hf _ _ _
    have hYb : ∀ ω, |Y ω| ≤ C := X_bound hC _ _ _
    have hint : ∀ ν : Measure Om, IsFiniteMeasure ν → Integrable (fun ω => |Y ω - m|) ν := fun ν _ =>
      Integrable.of_bound (hYc.sub continuous_const).abs.aestronglyMeasurable (C + |m|)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith [hYb ω]))
    have h1 : ∫ ω, Y ω ∂(μ₁ : Measure Om) - m = ∫ ω, (Y ω - m) ∂(μ₁ : Measure Om) := by
      rw [integral_sub (Integrable.of_bound hYc.aestronglyMeasurable C (Eventually.of_forall hYb))
        (integrable_const m)]
      simp
    rw [h1]
    have h2 := abs_integral_le_integral_abs (μ := (μ₁ : Measure Om)) (f := fun ω => Y ω - m)
    have h3 : (a : ℝ) * ∫ ω, |Y ω - m| ∂(μ₁ : Measure Om) ≤ ∫ ω, |Y ω - m| ∂(μ : Measure Om) := by
      rw [he, integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
        integral_smul_nnreal_measure, integral_smul_nnreal_measure]
      have : 0 ≤ b • ∫ ω, |Y ω - m| ∂(μ₂ : Measure Om) :=
        smul_nonneg b.2 (integral_nonneg fun _ => abs_nonneg _)
      rw [NNReal.smul_def, smul_eq_mul]
      linarith
    have h4 : (a : ℝ) * ∫ ω, |Y ω - m| ∂(μ₁ : Measure Om) ≤ a * ε := by linarith
    linarith [le_of_mul_le_mul_left h4 ha']
  exact eq_of_tr (k₀ := 0) fun f hf C hC k _ => key f hf C hC k

/-- An order-invariant limit of laws `ν^{n_i}(ω_i)` with `n_i → ∞` is extremal. -/
theorem extremal_of_limit {μ : ProbabilityMeasure Om} (hμ : OrderInvariant (μ : Measure Om))
    {ν : ℕ → ℕ} {w : ℕ → Om} (hν : Tendsto ν atTop atTop)
    (hω : Tendsto (fun i => nu (ν i) (w i)) atTop (𝓝 μ)) :
    ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ := by
  refine ⟨hμ, fun μ₁ μ₂ h₁ h₂ a b ha hb _ he =>
    ⟨half hμ h₁ hν hω ha he, half (μ₂ := μ₁) (b := a) hμ h₂ hν hω hb ?_⟩⟩
  rw [he, add_comm]

/-- Conjecture 7.7 when repeated labels are allowed. -/
theorem conjecture77' (μ : ProbabilityMeasure Om) (hμ : OrderInvariant (μ : Measure Om))
    (hω : ∃ ω, Generates ω μ) : ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ := by
  obtain ⟨ω, hω⟩ := hω
  exact extremal_of_limit hμ (ν := id) (w := fun _ => ω) tendsto_id hω

/-- **Conjecture 7.7 of Brightwell and Luczak** (arXiv:0901.0240): an order-invariant measure
generated by some outcome is extremal among order-invariant measures. -/
theorem conjecture77 (μ : ProbabilityMeasure Om) (hμ : IsOIM μ) (hω : ∃ ω, Generates ω μ) :
    ExtremalIn IsOIM μ := by
  refine ⟨hμ, fun μ₁ μ₂ h1 h2 a b ha hb hab he => ?_⟩
  exact (conjecture77' μ hμ.1 hω).2 μ₁ μ₂ h1.1 h2.1 a b ha hb hab he

end BL
