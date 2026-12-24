module

public import BL.Limits

/-!
# The extremal order-invariant measures are exactly the limits of finite posets

Corollary 1.4, when repeated labels are allowed. The converse of Theorem 1.2 is proved without
reversed martingales: if the averages `ν^j(f)` did not concentrate under an extremal `μ`,
conditioning on the event where they are large would give, in the limit, a non-trivial
decomposition of `μ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL

open CP CP.Stanley Classical

/-! ### The space of outcomes is compact and metrizable -/

lemma isClosed_sub : IsClosed {p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) | IsSuborder p.2} := by
  have c : ∀ i j, Continuous fun p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) => p.2 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  have hc : ∀ i j (b : Bool), IsClopen {p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) | p.2 i j = b} :=
    fun i j b => (isClopen_discrete {b}).preimage (c i j)
  simp only [IsSuborder, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => ?_)
  · exact isClosed_imp (hc i j true).isOpen isClosed_const
  · exact isClosed_imp (hc i j true).isOpen (isClosed_imp (hc j k true).isOpen (hc i k true).isClosed)

instance : SecondCountableTopology Om :=
  (Topology.IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : Om → (ℕ → unitInterval) × (ℕ → ℕ → Bool))).secondCountableTopology
instance : T2Space Om :=
  (Topology.IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : Om → (ℕ → unitInterval) × (ℕ → ℕ → Bool))).t2Space
instance : CompactSpace Om := isCompact_iff_compactSpace.1 isClosed_sub.isCompact
instance : TopologicalSpace.MetrizableSpace Om :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable Om

/-- Convergence in `Om` is coordinatewise. -/
lemma tendsto_om {ι : Type*} {l : Filter ι} {w : ι → Om} {ω : Om}
    (h1 : ∀ i, Tendsto (fun a => (w a).lab i) l (𝓝 (ω.lab i)))
    (h2 : ∀ i j, Tendsto (fun a => (w a).rel i j) l (𝓝 (ω.rel i j))) : Tendsto w l (𝓝 ω) := by
  refine tendsto_subtype_rng.2 ?_
  exact Tendsto.prodMk_nhds (tendsto_pi_nhds.2 h1)
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h2 i j)

/-- Truncation is uniformly close to the identity. -/
lemma tr_unif (f : BoundedContinuousFunction Om ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ ω, |f (tr k ω) - f ω| ≤ ε := by
  by_contra hc
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
  push Not at h
  choose w hw using h
  obtain ⟨ω, ψ, hψ, hl⟩ := CompactSpace.tendsto_subseq w
  have hl' : Tendsto (fun n => tr (φ (ψ n)) (w (ψ n))) atTop (𝓝 ω) := by
    have hk : Tendsto (fun n => φ (ψ n)) atTop atTop := (hφ.comp hψ).tendsto_atTop
    refine tendsto_om (fun i => ?_) fun i j => ?_
    · refine (((cont_lab i).tendsto ω).comp hl).congr' ?_
      filter_upwards [hk.eventually_gt_atTop i] with n hn
      simp [tr, Om.lab, hn]
    · refine (((cont_rel i j).tendsto ω).comp hl).congr' ?_
      filter_upwards [hk.eventually_gt_atTop j] with n hn
      simp [tr, Om.rel, hn]
  have h0 := (((f.continuous.tendsto ω).comp hl').sub ((f.continuous.tendsto ω).comp hl)).abs
  rw [sub_self, abs_zero] at h0
  obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds hε)).exists
  exact absurd (hw (ψ n)) (not_lt.2 hn.le)

/-! ### Conditioning -/

/-- Conditioning on `A`, or `μ` itself if `A` is a null set. -/
noncomputable def cnd (μ : ProbabilityMeasure Om) (A : Set Om) : ProbabilityMeasure Om :=
  if h : (μ : Measure Om) A ≠ 0 then
    ⟨ProbabilityTheory.cond (μ : Measure Om) A, ProbabilityTheory.cond_isProbabilityMeasure h⟩
  else μ

lemma cnd_integral (μ : ProbabilityMeasure Om) (A : Set Om) (g : Om → ℝ) :
    (μ : Measure Om).real A * ∫ ω, g ω ∂(cnd μ A : Measure Om) = ∫ ω in A, g ω ∂(μ : Measure Om) := by
  by_cases h : (μ : Measure Om) A ≠ 0
  · have e : (cnd μ A : Measure Om) = ProbabilityTheory.cond (μ : Measure Om) A :=
      congrArg (fun ρ : ProbabilityMeasure Om => (ρ : Measure Om)) (dite_eq_left h)
    rw [e, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.toReal_inv]
    have : (μ : Measure Om).real A ≠ 0 := by
      rw [Measure.real, ENNReal.toReal_ne_zero]; exact ⟨h, measure_ne_top _ _⟩
    rw [show ((μ : Measure Om) A).toReal = (μ : Measure Om).real A from rfl, mul_inv_cancel₀ this,
      one_mul]
  · have h := not_not.1 h
    rw [Measure.real, h, Measure.restrict_eq_zero.2 h]; simp

lemma cnd_sw {μ : ProbabilityMeasure Om} {A : Set Om} (hA : MeasurableSet A) {i : ℕ}
    (hμ : (μ : Measure Om).map (sw i) = μ) (hi : sw i ⁻¹' A = A) :
    (cnd μ A : Measure Om).map (sw i) = cnd μ A := by
  by_cases h : (μ : Measure Om) A ≠ 0
  · have e : (cnd μ A : Measure Om) = ProbabilityTheory.cond (μ : Measure Om) A :=
      congrArg (fun ρ : ProbabilityMeasure Om => (ρ : Measure Om)) (dite_eq_left h)
    have hm := (cont_sw i).measurable
    rw [e]
    ext t ht
    rw [Measure.map_apply hm ht, ProbabilityTheory.cond_apply hA, ProbabilityTheory.cond_apply hA]
    congr 1
    conv_rhs => rw [← hμ, Measure.map_apply hm (hA.inter ht), preimage_inter, hi]
  · have e : cnd μ A = μ := dite_eq_right h
    rw [e]; exact hμ

lemma conv_ext {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ κ κ' : ProbabilityMeasure X} {a b : NNReal}
    (h : ∀ g : BoundedContinuousFunction X ℝ, ∫ ω, g ω ∂(μ : Measure X) =
      a * ∫ ω, g ω ∂(κ : Measure X) + b * ∫ ω, g ω ∂(κ' : Measure X)) :
    (μ : Measure X) = a • (κ : Measure X) + b • (κ' : Measure X) := by
  have i1 : IsFiniteMeasure (μ : Measure X) := inferInstance
  have i2 : IsFiniteMeasure (a • (κ : Measure X) + b • (κ' : Measure X)) := inferInstance
  refine @ext_of_forall_integral_eq_of_IsFiniteMeasure _ _ _ _ _ _ _ i1 i2 fun g => ?_
  rw [integral_add_measure ((g.integrable _).smul_measure_nnreal)
    ((g.integrable _).smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, h g]
  rfl

/-! ### Concentration under an extremal measure -/

lemma X_eq_tr (f : Om → ℝ) (n : ℕ) (ω : Om) (hf : Continuous f) :
    X f n n le_rfl ω = ∫ ω', f (tr n ω') ∂(nu n ω : Measure Om) := by
  rw [nu_integral n ω (g := fun x => f (tr n x)) (hf.comp (cont_tr n)), X, ← Finset.sum_attach]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [tr_reorder le_rfl]

lemma X_sw {f : Om → ℝ} (hf : Continuous f) (ω : Om) {n i : ℕ} (hi : i + 1 < n) :
    X f n n le_rfl (sw i ω) = X f n n le_rfl ω := by
  rw [X_eq_tr f n _ hf, X_eq_tr f n _ hf, nu_of_sw ω hi]

/-- Under an extremal measure, the averages `ν^j(f)` are rarely much above the mean of `f`. -/
theorem conc_ext {μ : ProbabilityMeasure Om}
    (hμ : ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ)
    (f : BoundedContinuousFunction Om ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, (μ : Measure Om).real
      {ω | ∫ ω, f ω ∂(μ : Measure Om) + ε ≤ X f j j le_rfl ω} < δ := by
  by_contra hc
  set m := ∫ ω, f ω ∂(μ : Measure Om)
  set A : ℕ → Set Om := fun j => {ω | m + ε ≤ X f j j le_rfl ω}
  have hfr : ∃ᶠ j in atTop, δ ≤ (μ : Measure Om).real (A j) := by
    exact (not_eventually.1 hc).mono fun j hj => not_lt.1 hj
  have hsw := swapInv_of_orderInvariant hμ.1
  have hX : ∀ j, Continuous (X f j j le_rfl) := fun j => cont_X f.continuous _ _ _
  have hA : ∀ j, MeasurableSet (A j) := fun j =>
    (isClosed_le continuous_const (hX j)).measurableSet
  have hAi : ∀ j i, i + 1 < j → sw i ⁻¹' A j = A j := fun j i hi => by
    ext ω; simp only [A, mem_preimage, mem_ofPred_eq, X_sw f.continuous ω hi]
  have hbd : ∀ ω, |f ω| ≤ ‖f‖ := fun ω => f.norm_coe_le_norm ω
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ (atTop ⊓ 𝓟 {j | δ ≤ (μ : Measure Om).real (A j)})
    (frequently_mem_iff_neBot.1 hfr)
  have hU1 : (U : Filter ℕ) ≤ atTop := hU.trans inf_le_left
  have hU2 : ∀ᶠ j in (U : Filter ℕ), δ ≤ (μ : Measure Om).real (A j) :=
    (hU.trans inf_le_right) (mem_principal_self _)
  -- limits of the two conditioned measures and of the weights
  let p : ℕ → unitInterval := fun j => ⟨(μ : Measure Om).real (A j), measureReal_nonneg,
    measureReal_le_one⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, Tendsto (fun j => cnd μ (A j)) U (𝓝 κ) :=
    ⟨_, (U.map fun j => cnd μ (A j)).le_nhds_lim⟩
  obtain ⟨κ', hκ'⟩ : ∃ κ, Tendsto (fun j => cnd μ (A j)ᶜ) U (𝓝 κ) :=
    ⟨_, (U.map fun j => cnd μ (A j)ᶜ).le_nhds_lim⟩
  obtain ⟨a, ha⟩ : ∃ a, Tendsto p U (𝓝 a) := ⟨_, (U.map p).le_nhds_lim⟩
  have ha' : Tendsto (fun j => (μ : Measure Om).real (A j)) U (𝓝 (a : ℝ)) :=
    (continuous_subtype_val.tendsto a).comp ha
  have hδa : δ ≤ a := ge_of_tendsto ha' hU2
  have oκ : OrderInvariant (κ : Measure Om) := orderInvariant_of_swapInv
    (swapInv_of_tendsto (ν := id) hU1 (fun j i hi => cnd_sw (hA j) (hsw i) (hAi j i hi)) hκ)
  have oκ' : OrderInvariant (κ' : Measure Om) := orderInvariant_of_swapInv
    (swapInv_of_tendsto (ν := id) hU1 (fun j i hi => cnd_sw (hA j).compl (hsw i)
      (by rw [preimage_compl, hAi j i hi])) hκ')
  have lim : ∀ {κ : ProbabilityMeasure Om} {k : ℕ → ProbabilityMeasure Om}, Tendsto k U (𝓝 κ) →
      ∀ g : BoundedContinuousFunction Om ℝ, Tendsto (fun j => ∫ ω, g ω ∂(k j : Measure Om)) U
        (𝓝 (∫ ω, g ω ∂(κ : Measure Om))) := fun h =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
  -- the decomposition of `μ`
  have dec : ∀ g : BoundedContinuousFunction Om ℝ, ∫ ω, g ω ∂(μ : Measure Om) =
      a * ∫ ω, g ω ∂(κ : Measure Om) + (1 - a) * ∫ ω, g ω ∂(κ' : Measure Om) := by
    intro g
    have h1 := (ha'.mul (lim hκ g)).add ((ha'.const_sub 1).mul (lim hκ' g))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun j => ?_) h1
    rw [cnd_integral, ← probReal_compl_eq_one_sub (hA j), cnd_integral]
    exact (integral_add_compl (hA j) (g.integrable _)).symm
  have hκμ : κ = μ := by
    rcases eq_or_lt_of_le a.2.2 with h1 | h1
    · refine pm_ext fun g => ?_
      rw [dec g, h1]; ring
    · refine (hμ.2 κ κ' oκ oκ' ⟨a, a.2.1⟩ ⟨1 - a, by linarith⟩ (hδ.trans_le hδa)
        (by exact sub_pos.2 h1) (NNReal.eq (add_sub_cancel (a : ℝ) 1)) (conv_ext dec)).1
  -- but `f` has a larger mean under `κ`
  have hbig : m + ε / 2 ≤ ∫ ω, f ω ∂(κ : Measure Om) := by
    refine ge_of_tendsto (lim hκ f) ?_
    filter_upwards [hU2, hU1 (tr_unif f (half_pos hε))] with j h1 h2
    have hp : 0 < (μ : Measure Om).real (A j) := hδ.trans_le h1
    have oi : OIAt (cnd μ (A j) : Measure Om) j :=
      oiAt_of_swap fun i hi => cnd_sw (hA j) (hsw i) (hAi j i hi)
    have e1 := integral_X oi f.continuous hbd le_rfl
    have hint : ∀ g : Om → ℝ, Continuous g → (∀ ω, |g ω| ≤ ‖f‖) → ∀ ρ : Measure Om,
        IsFiniteMeasure ρ → Integrable g ρ := fun g hg h ρ _ =>
      Integrable.of_bound hg.aestronglyMeasurable _ (Eventually.of_forall h)
    have e2 : m + ε ≤ ∫ ω, X f j j le_rfl ω ∂(cnd μ (A j) : Measure Om) := by
      refine le_of_mul_le_mul_left ?_ hp
      rw [cnd_integral]
      have := setIntegral_mono_on (μ := (μ : Measure Om)) (s := A j) (f := fun _ => m + ε)
        (g := X f j j le_rfl) (integrable_const _).integrableOn
        (hint _ (hX j) (X_bound hbd _ _ _) _ inferInstance).integrableOn (hA j) fun ω hω => hω
      simpa using this
    have e3 : ∫ ω, f (tr j ω) ∂(cnd μ (A j) : Measure Om) ≤
        ∫ ω, (f ω + ε / 2) ∂(cnd μ (A j) : Measure Om) :=
      integral_mono (hint _ (f.continuous.comp (cont_tr j)) (fun _ => hbd _) _ inferInstance)
        ((f.integrable _).add (integrable_const _)) fun ω => by
          have := (abs_le.1 (h2 ω)).2; simp only; linarith
    rw [integral_add (f.integrable _) (integrable_const _)] at e3
    simp at e3
    linarith
  rw [hκμ] at hbig
  linarith

/-- Two-sided version, for finitely many functions, on a set of full measure. -/
theorem exists_good {μ : ProbabilityMeasure Om}
    (hμ : ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ) {S : Set Om}
    (hS : ∀ᵐ ω ∂(μ : Measure Om), ω ∈ S) (F : Finset (BoundedContinuousFunction Om ℝ)) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ N, ∃ ω ∈ S, ∀ f ∈ F, |X f n n le_rfl ω - ∫ ω, f ω ∂(μ : Measure Om)| < ε := by
  set δ : ℝ := 1 / (2 * (F.card + 1))
  have hδ : 0 < δ := by positivity
  have h1 : ∀ f ∈ F, ∀ᶠ j in atTop, (μ : Measure Om).real
      {ω | ∫ ω, f ω ∂(μ : Measure Om) + ε ≤ X f j j le_rfl ω} < δ := fun f _ => conc_ext hμ f hε hδ
  have h2 : ∀ f ∈ F, ∀ᶠ j in atTop, (μ : Measure Om).real
      {ω | ∫ ω, (-f) ω ∂(μ : Measure Om) + ε ≤ X (-f : BoundedContinuousFunction Om ℝ) j j le_rfl ω}
        < δ := fun f _ => conc_ext hμ (-f) hε hδ
  obtain ⟨n, hn, h1, h2⟩ := ((eventually_ge_atTop N).and
    (((Finset.eventually_all F).2 h1).and ((Finset.eventually_all F).2 h2))).exists
  refine ⟨n, hn, ?_⟩
  by_contra hc
  push Not at hc
  set B1 : BoundedContinuousFunction Om ℝ → Set Om := fun f =>
    {ω | ∫ ω, f ω ∂(μ : Measure Om) + ε ≤ X f n n le_rfl ω}
  set B2 : BoundedContinuousFunction Om ℝ → Set Om := fun f =>
    {ω | ∫ ω, (-f) ω ∂(μ : Measure Om) + ε ≤ X (-f : BoundedContinuousFunction Om ℝ) n n le_rfl ω}
  have hcov : ∀ᵐ ω ∂(μ : Measure Om), ω ∈ ⋃ f ∈ F, (B1 f ∪ B2 f) := by
    filter_upwards [hS] with ω hω
    obtain ⟨f, hf, h⟩ := hc ω hω
    refine mem_iUnion₂.2 ⟨f, hf, ?_⟩
    have hneg : X (-f : BoundedContinuousFunction Om ℝ) n n le_rfl ω = - X f n n le_rfl ω := by
      simp [X, neg_div]
    rcases le_abs.1 h with h | h
    · refine Or.inl (mem_ofPred_eq.mpr ?_); linarith
    · refine Or.inr (mem_ofPred_eq.mpr ?_); rw [hneg]
      simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg]; linarith
  have hone : (μ : Measure Om).real (⋃ f ∈ F, (B1 f ∪ B2 f)) = 1 := by
    have e : (μ : Measure Om) (⋃ f ∈ F, (B1 f ∪ B2 f)) = 1 := (mem_ae_iff_prob_eq_one ?_).1 hcov
    · rw [Measure.real, e]; simp
    · refine (MeasurableSet.biUnion F.countable_toSet fun f _ => MeasurableSet.union ?_ ?_)
      · exact (isClosed_le continuous_const (cont_X f.continuous _ _ _)).measurableSet
      · exact (isClosed_le continuous_const (cont_X (-f).continuous _ _ _)).measurableSet
  have hle : (μ : Measure Om).real (⋃ f ∈ F, (B1 f ∪ B2 f)) ≤ ∑ _f ∈ F, (δ + δ) :=
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun f hf =>
      (measureReal_union_le _ _).trans (add_le_add (h1 f hf).le (h2 f hf).le))
  rw [hone, Finset.sum_const, nsmul_eq_mul] at hle
  have : (F.card : ℝ) * (δ + δ) < 1 := by
    have : δ + δ = 1 / (F.card + 1) := by simp only [δ]; field_simp; ring
    rw [this, mul_one_div, div_lt_one (by positivity)]; linarith
  linarith

lemma nu_tr (f : Om → ℝ) (hf : Continuous f) (n : ℕ) (ω : Om) :
    ∫ ω', f ω' ∂(nu n (tr n ω) : Measure Om) = X f n n le_rfl ω := by
  have hr : (tr n ω).res n = ω.res n := by
    funext a b; simp [Om.res, tr, Om.rel]
  have h1 : ∀ x, x ∈ linExts n ((tr n ω).res n) ↔ x ∈ linExts n (ω.res n) := fun x => by rw [hr]
  rw [nu_integral n _ hf, X, ← Finset.sum_attach (linExts n (ω.res n))]
  congr 1
  swap
  · rw [hr]
  refine Finset.sum_bij' (fun s _ => ⟨s.1, (h1 _).1 s.2⟩) (fun s _ => ⟨s.1, (h1 _).2 s.2⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ => rfl) (fun _ _ => rfl) fun s _ => ?_
  simp only
  have hs := mem_linExts.1 s.2
  rw [← tr_reorder le_rfl ω s.1 (mem_linExts.1 ((h1 _).1 s.2))]
  congr 1
  apply Om.ext'
  · intro a
    change (if lift n s.1 a < n then ω.lab (lift n s.1 a) else 0) = if a < n then ω.lab (lift n s.1 a) else 0
    by_cases ha : a < n
    · have : lift n s.1 a < n := by rw [show lift n s.1 a = _ from lift_lt s.1 ⟨a, ha⟩]; exact Fin.is_lt _
      rw [ite_eq_left ha, ite_eq_left this]
    · have : ¬ lift n s.1 a < n := by rwa [lift_ge s.1 (not_lt.1 ha)]
      rw [ite_eq_right ha, ite_eq_right this]
  · intro a b
    change (decide (lift n s.1 b < n) && ω.rel (lift n s.1 a) (lift n s.1 b)) =
      (decide (b < n) && ω.rel (lift n s.1 a) (lift n s.1 b))
    congr 1
    by_cases ha : b < n
    · have : lift n s.1 b < n := by rw [show lift n s.1 b = _ from lift_lt s.1 ⟨b, ha⟩]; exact Fin.is_lt _
      simp [ha, this]
    · have : ¬ lift n s.1 b < n := by rwa [lift_ge s.1 (not_lt.1 ha)]
      simp [ha, this]

/-- **Converse of Theorem 1.2**, in a precise form: an extremal order-invariant measure `μ` is a
limit of laws `ν^{n_i}(ω_i)` with `n_i → ∞` and `ω_i` in any given set of full measure. The same
sequence works for the truncated outcomes, which are records of finite posets. -/
theorem extremal_limit {μ : ProbabilityMeasure Om}
    (hμ : ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ) {S : Set Om}
    (hS : ∀ᵐ ω ∂(μ : Measure Om), ω ∈ S) :
    ∃ (ν : ℕ → ℕ) (w : ℕ → Om), Tendsto ν atTop atTop ∧ (∀ i, w i ∈ S) ∧
      Tendsto (fun i => nu (ν i) (w i)) atTop (𝓝 μ) ∧
      Tendsto (fun i => nu (ν i) (tr (ν i) (w i))) atTop (𝓝 μ) := by
  let ι := Finset (BoundedContinuousFunction Om ℝ) × ℕ
  have hex : ∀ p : ι, ∃ q : ℕ × Om, p.2 ≤ q.1 ∧ q.2 ∈ S ∧
      ∀ f ∈ p.1, |X f q.1 q.1 le_rfl q.2 - ∫ ω, f ω ∂(μ : Measure Om)| < 1 / ((p.2 : ℝ) + 1) :=
    fun p => by
      obtain ⟨n, hn, ω, hω, h⟩ := exists_good hμ hS p.1 p.2 (ε := 1 / ((p.2 : ℝ) + 1)) (by positivity)
      exact ⟨(n, ω), hn, hω, h⟩
  choose q hq1 hq2 hq3 using hex
  have hsnd : Tendsto (fun p : ι => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hν : Tendsto (fun p : ι => (q p).1) atTop atTop := tendsto_atTop_mono hq1 hsnd
  have hXlim : ∀ f : BoundedContinuousFunction Om ℝ,
      Tendsto (fun p : ι => X f (q p).1 (q p).1 le_rfl (q p).2) atTop
        (𝓝 (∫ ω, f ω ∂(μ : Measure Om))) := by
    intro f
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd)
    filter_upwards [eventually_ge_atTop (({f}, 0) : ι)] with p hp
    exact (hq3 p f (hp.1 (Finset.mem_singleton_self f))).le
  have lim2 : Tendsto (fun p : ι => nu (q p).1 (tr (q p).1 (q p).2)) atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    simp only [nu_tr f f.continuous]
    exact hXlim f
  have lim1 : Tendsto (fun p : ι => nu (q p).1 (q p).2) atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [(Metric.tendsto_nhds.1 (hXlim f)) (ε / 2) (half_pos hε),
      hν.eventually (tr_unif f (show 0 < ε / 2 by positivity))] with p h1 h2
    rw [Real.dist_eq] at h1 ⊢
    rw [X_eq_tr f _ _ f.continuous] at h1
    have h3 : |∫ ω, f ω ∂(nu (q p).1 (q p).2 : Measure Om) -
        ∫ ω, f (tr (q p).1 ω) ∂(nu (q p).1 (q p).2 : Measure Om)| ≤ ε / 2 := by
      have hi : Integrable (fun ω => f (tr (q p).1 ω)) (nu (q p).1 (q p).2 : Measure Om) :=
        Integrable.of_bound (f.continuous.comp (cont_tr _)).aestronglyMeasurable ‖f‖
          (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
      rw [← integral_sub (f.integrable _) hi]
      have := norm_integral_le_of_norm_le_const (μ := (nu (q p).1 (q p).2 : Measure Om))
        (f := fun ω => f ω - f (tr (q p).1 ω)) (C := ε / 2)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_sub_comm]; exact h2 ω)
      simpa using this
    have := abs_add_le (∫ ω, f ω ∂(nu (q p).1 (q p).2 : Measure Om) -
        ∫ ω, f (tr (q p).1 ω) ∂(nu (q p).1 (q p).2 : Measure Om))
      (∫ ω, f (tr (q p).1 ω) ∂(nu (q p).1 (q p).2 : Measure Om) - ∫ ω, f ω ∂(μ : Measure Om))
    rw [sub_add_sub_cancel] at this
    linarith
  obtain ⟨V, hV⟩ := ((𝓝 μ).exists_antitone_basis)
  have hchoose : ∀ i : ℕ, ∃ p : ι, i ≤ (q p).1 ∧ nu (q p).1 (q p).2 ∈ V i ∧
      nu (q p).1 (tr (q p).1 (q p).2) ∈ V i := fun i =>
    ((hν.eventually_ge_atTop i).and ((lim1.eventually (hV.1.mem_of_mem trivial)).and
      (lim2.eventually (hV.1.mem_of_mem trivial)))).exists
  choose r hr1 hr2 hr3 using hchoose
  exact ⟨fun i => (q (r i)).1, fun i => (q (r i)).2, tendsto_atTop_mono hr1 tendsto_id,
    fun i => hq2 _, hV.tendsto hr2, hV.tendsto hr3⟩

section
variable {Q : Type*} [Fintype Q] [PartialOrder Q]

lemma record_lab (c : Q → unitInterval) (σ : Q ≃ Fin (Fintype.card Q)) (hσ) (i : ℕ) :
    (record c σ hσ).lab i = if h : i < Fintype.card Q then c (σ.symm ⟨i, h⟩) else 0 := rfl

lemma record_rel (c : Q → unitInterval) (σ : Q ≃ Fin (Fintype.card Q)) (hσ) (i j : ℕ) :
    (record c σ hσ).rel i j = if h : i < Fintype.card Q ∧ j < Fintype.card Q then
      decide (σ.symm ⟨i, h.1⟩ < σ.symm ⟨j, h.2⟩) else false := rfl

/-- If `v` embeds `Q` in the first elements of `ω`, in order, then `tr |Q| ω` is a record of `Q`. -/
lemma record_eq (ω : Om) (v : Q → ℕ) (hlt : ∀ x y, x < y ↔ ω.rel (v x) (v y) = true)
    (σ : Q ≃ Fin (Fintype.card Q)) (hv : ∀ x, (σ x : ℕ) = v x) (hσ) :
    record (fun x => ω.lab (v x)) σ hσ = tr (Fintype.card Q) ω := by
  have hs : ∀ i (h : i < Fintype.card Q), v (σ.symm ⟨i, h⟩) = i := fun i h => by
    rw [← hv, Equiv.apply_symm_apply]
  apply Om.ext'
  · intro i
    rw [record_lab]
    change _ = if i < Fintype.card Q then ω.lab i else 0
    by_cases h : i < Fintype.card Q
    · rw [dite_eq_left h, ite_eq_left h, hs i h]
    · rw [dite_eq_right h, ite_eq_right h]
  · intro i j
    rw [record_rel]
    change _ = (decide (j < Fintype.card Q) && ω.rel i j)
    by_cases h : i < Fintype.card Q ∧ j < Fintype.card Q
    · rw [dite_eq_left h]
      simp only [hlt, hs, h.2, decide_true, Bool.true_and, Bool.decide_eq_true]
    · rw [dite_eq_right h]
      by_contra hc
      have hc := Bool.eq_true_of_not_eq_false (Ne.symm hc)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact h ⟨(ω.2.1 _ _ hc.2).trans hc.1, hc.1⟩

lemma posetMeasure_eq_tr (ω : Om) (v : Q → ℕ) (hlt : ∀ x y, x < y ↔ ω.rel (v x) (v y) = true)
    (σ : Q ≃ Fin (Fintype.card Q)) (hv : ∀ x, (σ x : ℕ) = v x) :
    posetMeasure (fun x => ω.lab (v x)) = nuMeasure (Fintype.card Q) (tr (Fintype.card Q) ω) := by
  have hσ : σ ∈ (linearExtensions : Finset (Q ≃ Fin (Fintype.card Q))) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a b h => Fin.lt_def.2 (by
      rw [hv, hv]; exact ω.2.1 _ _ ((hlt a b).1 h))⟩
  rw [posetMeasure_eq _ σ hσ, record_eq ω v hlt σ hv hσ]

end

/-- The position of an element of `Pt ω n`. -/
def Pt.pos {ω : Om} {n : ℕ} (a : Pt ω n) : ℕ := Fin.val (n := n) a

/-- The truncated outcome `tr n ω` is the record of the poset formed by the first `n` elements. -/
lemma posetMeasure_outcome (ω : Om) (n : ℕ) (hn : n = Fintype.card (Pt ω n)) :
    posetMeasure (fun a : Pt ω n => ω.lab a.pos) = nuMeasure n (tr n ω) := by
  have h := posetMeasure_eq_tr (Q := Pt ω n) ω Pt.pos (fun _ _ => Iff.rfl) (finCongr hn) fun _ => rfl
  rw [← hn] at h
  exact h

/-! ### Corollary 1.4 -/

/-- Limits of laws `ν^{n_i}(ω_i)` with `n_i → ∞`, as an intersection of closures. -/
lemma limit_iff (μ : ProbabilityMeasure Om) :
    (∃ (ν : ℕ → ℕ) (w : ℕ → Om), Tendsto ν atTop atTop ∧
      Tendsto (fun i => nu (ν i) (w i)) atTop (𝓝 μ)) ↔
    μ ∈ ⋂ N : ℕ, closure {ρ | ∃ n ≥ N, ∃ ω, ρ = nu n ω} := by
  rw [mem_iInter]
  constructor
  · rintro ⟨ν, w, hν, hw⟩ N
    refine mem_closure_of_tendsto hw ?_
    filter_upwards [hν.eventually_ge_atTop N] with i hi
    exact ⟨ν i, hi, w i, rfl⟩
  · intro h
    obtain ⟨V, hV⟩ := ((𝓝 μ).exists_antitone_basis)
    have : ∀ i, ∃ n ≥ i, ∃ ω, nu n ω ∈ V i := fun i => by
      obtain ⟨_, h1, n, hn, ω, rfl⟩ := mem_closure_iff_nhds.1 (h i) (V i) (hV.1.mem_of_mem trivial)
      exact ⟨n, hn, ω, h1⟩
    choose n hn w hw using this
    exact ⟨n, w, tendsto_atTop_mono hn tendsto_id, hV.tendsto hw⟩

theorem extremal_iff_limit (μ : ProbabilityMeasure Om) :
    ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ ↔
      ∃ (ν : ℕ → ℕ) (w : ℕ → Om), Tendsto ν atTop atTop ∧
        Tendsto (fun i => nu (ν i) (w i)) atTop (𝓝 μ) := by
  constructor
  · intro h
    obtain ⟨ν, w, h1, -, h2, -⟩ := extremal_limit h (S := univ) (Eventually.of_forall fun _ => mem_univ _)
    exact ⟨ν, w, h1, h2⟩
  · rintro ⟨ν, w, h1, h2⟩
    exact limit_extremal h1 h2

/-- **Corollary 1.4.** When repeated labels are allowed, the extremal order-invariant measures are
exactly the weak limits of uniform linear extensions of finite labeled posets with sizes tending to
infinity. -/
theorem extremal_iff_poset_limit (μ : ProbabilityMeasure Om) :
    ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ ↔
      ∃ (Q : ℕ → Type) (_ : ∀ n, Fintype (Q n)) (_ : ∀ n, PartialOrder (Q n))
        (c : ∀ n, Q n → unitInterval), Tendsto (fun n => Fintype.card (Q n)) atTop atTop ∧
          Tendsto (fun n => posetLaw (c n)) atTop (𝓝 μ) := by
  constructor
  · intro h
    obtain ⟨ν, w, h1, -, -, h2⟩ := extremal_limit h (S := univ) (Eventually.of_forall fun _ => mem_univ _)
    have hc : ∀ i, ν i = Fintype.card (Pt (w i) (ν i)) := fun i => (Fintype.card_fin (ν i)).symm
    refine ⟨fun i => Pt (w i) (ν i), fun i => inferInstance, fun i => inferInstance,
      fun i a => (w i).lab a.pos, ?_, ?_⟩
    · exact h1.congr hc
    · exact h2.congr fun i => Subtype.ext (posetMeasure_outcome (w i) (ν i) (hc i)).symm
  · rintro ⟨Q, i1, i2, c, h1, h2⟩
    exact limits_extremal Q c h1 μ h2

/-- **Corollary 1.4, closedness.** When repeated labels are allowed, the extremal order-invariant
measures form a closed set. -/
theorem isClosed_extremal :
    IsClosed {μ : ProbabilityMeasure Om | ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ} := by
  have : {μ : ProbabilityMeasure Om | ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ} =
      ⋂ N : ℕ, closure {ρ | ∃ n ≥ N, ∃ ω, ρ = nu n ω} := by
    ext μ; exact (extremal_iff_limit μ).trans (limit_iff μ)
  rw [this]
  exact isClosed_iInter fun _ => isClosed_closure

/-- The order-invariant measures form a compact set. -/
theorem isCompact_orderInvariant :
    IsCompact {μ : ProbabilityMeasure Om | OrderInvariant (μ : Measure Om)} := by
  refine IsClosed.isCompact ?_
  have : {μ : ProbabilityMeasure Om | OrderInvariant (μ : Measure Om)} =
      ⋂ i, {μ : ProbabilityMeasure Om | μ.map (sw i) = μ} := by
    ext μ
    rw [mem_ofPred_eq, orderInvariant_iff, mem_iInter]
    exact forall_congr' fun i => ⟨fun h => Subtype.ext h, fun h => congrArg
      (fun ρ : ProbabilityMeasure Om => (ρ : Measure Om)) h⟩
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq (ProbabilityMeasure.continuous_map (cont_sw i)) continuous_id

end BL
