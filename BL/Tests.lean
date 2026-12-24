module

public import BL.Defs

/-! Tests of the definitions of `BL/Defs.lean`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
namespace BL.Fid

/-! ### instances -/
example : (inferInstance : TopologicalSpace Bool) = ⊥ := DiscreteTopology.eq_bot
example : (inferInstance : MeasurableSpace Om) = borel Om := BorelSpace.measurable_eq
example : (inferInstance : TopologicalSpace Om) =
  TopologicalSpace.induced (fun ω => (fun i => ω.lab i, fun i j => ω.rel i j)) inferInstance := rfl
theorem cont_lab (i) : Continuous fun ω : Om => ω.lab i :=
  (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
theorem cont_rel (i j) : Continuous fun ω : Om => ω.rel i j :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

theorem isClosed_sub : IsClosed {p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) | IsSuborder p.2} := by
  have c : ∀ i j, Continuous fun p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) => p.2 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  have hc : ∀ i j (b : Bool), IsClopen {p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) | p.2 i j = b} :=
    fun i j b => (isClopen_discrete {b}).preimage (c i j)
  simp only [IsSuborder, setOf_and, setOf_forall]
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

/-- weak convergence = Billingsley's definition -/
theorem generates_iff (ω μ) : Generates ω μ ↔ ∀ f : BoundedContinuousFunction Om ℝ,
    Tendsto (fun k => ∫ x, f x ∂(nuMeasure k ω)) atTop (𝓝 (∫ x, f x ∂(μ : Measure Om))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

theorem meas_basic {k} {B : Fin k → Set unitInterval} (hB : ∀ a, MeasurableSet (B a)) (r) :
    MeasurableSet (basicEvent k B r) := by
  have : basicEvent k B r = (⋂ a : Fin k, (fun ω : Om => ω.lab a) ⁻¹' B a) ∩
      ⋂ a : Fin k, ⋂ b : Fin k, (fun ω : Om => ω.rel a b) ⁻¹' {r a b} := by
    ext ω; simp [basicEvent, Om.res, funext_iff]
  rw [this]
  exact (MeasurableSet.iInter fun a => (cont_lab _).measurable (hB a)).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      (cont_rel _ _).measurable (measurableSet_singleton _))

theorem meas_repeat : MeasurableSet {ω : Om | ∃ i j, i ≠ j ∧ ω.lab i = ω.lab j} := by
  simp only [setOf_exists, setOf_and]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (MeasurableSet.const _).inter (isClosed_eq (cont_lab i) (cont_lab j)).measurableSet

/-- the basic events generate the sigma-algebra of `Om` -/
theorem gen_basic : (inferInstance : MeasurableSpace Om) = MeasurableSpace.generateFrom
    {E | ∃ k B r, (∀ a, MeasurableSet (B a)) ∧ E = basicEvent k B r} := by
  apply le_antisymm
  · set m := MeasurableSpace.generateFrom
      {E | ∃ k B r, (∀ a, MeasurableSet (B a)) ∧ E = basicEvent k B r}
    have key : ∀ k (r : Fin k → Fin k → Bool) (B : Fin k → Set unitInterval),
        (∀ a, MeasurableSet (B a)) → MeasurableSet[m] (basicEvent k B r) := fun k r B h =>
      MeasurableSpace.measurableSet_generateFrom ⟨k, B, r, h, rfl⟩
    have h1 : ∀ i, Measurable[m] fun ω : Om => ω.lab i := by
      intro i S hS
      have : (fun ω : Om => ω.lab i) ⁻¹' S =
          ⋃ r, basicEvent (i+1) (fun a => if a = Fin.last i then S else univ) r := by
        ext ω
        simp only [mem_preimage, mem_iUnion, basicEvent, mem_setOf_eq]
        constructor
        · intro h
          refine ⟨_, fun a => ?_, rfl⟩
          split_ifs with ha
          · subst ha; simpa using h
          · trivial
        · rintro ⟨r, h, -⟩
          simpa using h (Fin.last i)
      rw [this]
      exact MeasurableSet.iUnion fun r => key _ _ _ fun a => by split_ifs <;> simp [hS]
    have h2 : ∀ i j, Measurable[m] fun ω : Om => ω.rel i j := by
      intro i j S _
      have : (fun ω : Om => ω.rel i j) ⁻¹' S =
          ⋃ r : {r : Fin (i+j+1) → Fin (i+j+1) → Bool // r ⟨i, by omega⟩ ⟨j, by omega⟩ ∈ S},
            basicEvent (i+j+1) (fun _ => univ) r.1 := by
        ext ω
        simp only [mem_preimage, mem_iUnion, basicEvent, mem_setOf_eq, mem_univ, true_and,
          implies_true, Subtype.exists, exists_prop]
        exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨r, h, e⟩ => by rw [← e] at h; exact h⟩
      rw [this]
      exact MeasurableSet.iUnion fun r => key _ _ _ fun a => MeasurableSet.univ
    have h3 : Measurable[m] (Subtype.val : Om → _) := by
      have a1 : Measurable[m] fun ω : Om => ω.1.1 := measurable_pi_iff.2 h1
      have a2 : Measurable[m] fun ω : Om => ω.1.2 :=
        measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h2 i j
      exact a1.prodMk a2
    exact measurable_iff_comap_le.1 h3
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨k, B, r, h, rfl⟩
    exact meas_basic h r

/-! ### nu : proportion, and Lemma 4.1 -/
theorem nu_apply (k ω) {E : Set Om} (hE : MeasurableSet E) : open Classical in
    nuMeasure k ω E = ((linExts k (ω.res k)).attach.filter
      (fun s => reorder ω k s.1 (mem_linExts.1 s.2) ∈ E)).card / (linExts k (ω.res k)).card := by
  classical
  simp [nuMeasure, Measure.dirac_apply' _ hE, indicator_apply, Finset.sum_boole, ENNReal.div_eq_inv_mul]

theorem reorder_mem_basic {ω k s hs} {B r} : reorder ω k s hs ∈ basicEvent k B r ↔
    (∀ a, ω.lab (s a) ∈ B a) ∧ ∀ a b, ω.rel (s a) (s b) = r a b := by
  have h : ∀ a : Fin k, (lift k s a : ℕ) = s a := lift_lt s
  change ((∀ a : Fin k, ω.lab (lift k s a) ∈ B a) ∧
    (fun a b : Fin k => ω.rel (lift k s a) (lift k s b)) = r) ↔ _
  simp only [h, funext_iff]

/-- **Lemma 4.1** of the paper for the Lean definitions: fixes the direction of `s` in both. -/
theorem lemma41' (k : ℕ) (ω : Om) (B : Fin k → Set unitInterval) (r : Fin k → Fin k → Bool)
    (s : Equiv.Perm (Fin k)) (hB : ∀ a, MeasurableSet (B a)) (hr : IsFinSuborder k r)
    (hs : IsLinExt k r s) : nuMeasure k ω (basicEvent k B r) =
      nuMeasure k ω (basicEvent k (fun a => B (s a)) (fun a b => r (s a) (s b))) := by
  classical
  rw [nu_apply _ _ (meas_basic hB _), nu_apply _ _ (meas_basic (fun a => hB (s a)) _)]
  congr 2
  refine Finset.card_bij' (fun t ht => ⟨t.1 * s, ?_⟩) (fun t ht => ⟨t.1 * s⁻¹, ?_⟩) ?_ ?_ ?_ ?_
  · rw [Finset.mem_filter, reorder_mem_basic] at ht
    refine mem_linExts.2 fun a b h => hs a b ?_
    rw [← ht.2.2]; exact h
  · rw [Finset.mem_filter, reorder_mem_basic] at ht
    refine mem_linExts.2 fun a b h => hr.1 a b ?_
    have := ht.2.2 (s⁻¹ a) (s⁻¹ b)
    simp only [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
    rw [← this]; exact h
  · intro t ht
    rw [Finset.mem_filter, reorder_mem_basic] at ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_attach _ _, reorder_mem_basic.2 ⟨fun a => ht.2.1 (s a), fun a b => ht.2.2 (s a) (s b)⟩⟩
  · intro t ht
    rw [Finset.mem_filter, reorder_mem_basic] at ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_attach _ _, reorder_mem_basic.2 ⟨fun a => by simpa using ht.2.1 (s⁻¹ a),
      fun a b => by simpa using ht.2.2 (s⁻¹ a) (s⁻¹ b)⟩⟩
  · intro t _; ext; simp
  · intro t _; ext; simp

/-! ### convexity, extremality -/
/-- conclusion `μ₁ = μ ∧ μ₂ = μ` versus `μ₁ = μ₂`. -/
theorem extremal_iff (C μ) : ExtremalIn C μ ↔ C μ ∧ ¬ ∃ μ₁ μ₂ : ProbabilityMeasure Om, C μ₁ ∧ C μ₂ ∧
    μ₁ ≠ μ₂ ∧ ∃ a b : NNReal, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      (μ : Measure Om) = a • (μ₁ : Measure Om) + b • (μ₂ : Measure Om) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h ⟨μ₁, μ₂, h1, h2, hne, a, b, ha, hb, hab, e⟩
    obtain ⟨e1, e2⟩ := h μ₁ μ₂ h1 h2 a b ha hb hab e
    exact hne (e1.trans e2.symm)
  · intro h μ₁ μ₂ h1 h2 a b ha hb hab e
    have h12 : μ₁ = μ₂ := by
      by_contra hne; exact h ⟨μ₁, μ₂, h1, h2, hne, a, b, ha, hb, hab, e⟩
    subst h12
    rw [← add_smul, hab, one_smul] at e
    have := Subtype.ext e
    exact ⟨this.symm, this.symm⟩

/-- For a measure with distinct labels the two classes give the same extremality. -/
theorem extremal_class (μ : ProbabilityMeasure Om) (hd : DistinctLabels (μ : Measure Om)) :
    ExtremalIn IsOIM μ ↔ ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ := by
  constructor
  · rintro ⟨h, H⟩
    refine ⟨h.1, fun μ₁ μ₂ h1 h2 a b ha hb hab e => ?_⟩
    have hd' := hd
    rw [DistinctLabels, e] at hd'
    simp only [Measure.add_apply, Measure.smul_apply, add_eq_zero, smul_eq_zero, ha.ne', hb.ne',
      false_or] at hd'
    exact H μ₁ μ₂ ⟨h1, hd'.1⟩ ⟨h2, hd'.2⟩ a b ha hb hab e
  · rintro ⟨h, H⟩
    exact ⟨⟨h, hd⟩, fun μ₁ μ₂ h1 h2 => H μ₁ μ₂ h1.1 h2.1⟩

/-! ### uniqueness of the linear extension: k = 0, 1 and chains -/
theorem reorder_one (ω : Om) (k) (h) : reorder ω k 1 h = ω := by
  apply Subtype.ext; simp [reorder, Om.lab, Om.rel]

theorem nu_of_unique (ω : Om) (k) (h : ∀ s, IsLinExt k (ω.res k) s → s = 1) :
    nuMeasure k ω = Measure.dirac ω := by
  have hu : linExts k (ω.res k) = {1} := by
    ext s; rw [mem_linExts, Finset.mem_singleton]
    exact ⟨h s, fun e => e ▸ mem_linExts.1 (one_mem_linExts ω k)⟩
  have : ∀ s : {s // s ∈ linExts k (ω.res k)},
      reorder ω k s.1 (mem_linExts.1 s.2) = ω := by
    rintro ⟨s, hs⟩
    obtain rfl := h s (mem_linExts.1 hs)
    exact reorder_one ω k _
  simp [nuMeasure, this, hu]

theorem nu_zero (ω : Om) : nuMeasure 0 ω = Measure.dirac ω :=
  nu_of_unique ω 0 fun s _ => Subsingleton.elim _ _
theorem nu_one (ω : Om) : nuMeasure 1 ω = Measure.dirac ω :=
  nu_of_unique ω 1 fun s _ => Subsingleton.elim _ _

/-- the infinite chain `x 0 < x 1 < …` -/
def chain (x : ℕ → unitInterval) : Om :=
  ⟨(x, fun i j => decide (i < j)), by simp, by simpa using fun i j k => lt_trans⟩

theorem perm_mono {k} (s : Equiv.Perm (Fin k)) (h : ∀ a b, s a < s b → a < b) : s = 1 := by
  have hm : StrictMono (s⁻¹ : Equiv.Perm (Fin k)) := fun a b hab => h _ _ (by simpa using hab)
  have h1 : (s⁻¹ : Equiv.Perm (Fin k)) = 1 := by
    ext a
    have := congrArg (fun e : Fin k ≃o Fin k => (e a : ℕ)) (Subsingleton.elim
      (StrictMono.orderIsoOfSurjective _ hm (s⁻¹ : Equiv.Perm (Fin k)).surjective) (OrderIso.refl _))
    simpa using this
  exact inv_eq_one.1 h1

theorem nu_chain (x k) : nuMeasure k (chain x) = Measure.dirac (chain x) :=
  nu_of_unique _ _ fun s hs => perm_mono s fun a b h => hs a b (by
    simpa [Om.res, Om.rel, chain] using h)

noncomputable def dir (ω : Om) : ProbabilityMeasure Om := ⟨Measure.dirac ω, inferInstance⟩

theorem gen_chain (x) : Generates (chain x) (dir (chain x)) := by
  have : (fun k => nu k (chain x)) = fun _ => dir (chain x) := by
    funext k; exact Subtype.ext (nu_chain x k)
  rw [Generates, this]; exact tendsto_const_nhds

/-- order-invariance of `δ_chain`, obtained from Lemma 4.1 since `ν^k = δ` for all `k`. -/
theorem oi_chain (x) : OrderInvariant (dir (chain x) : Measure Om) := by
  intro k B r s hB hr hs
  have := lemma41' k (chain x) B r s hB hr hs
  rwa [nu_chain] at this

theorem oim_chain {x : ℕ → unitInterval} (hx : Function.Injective x) : IsOIM (dir (chain x)) := by
  refine ⟨oi_chain x, ?_⟩
  change Measure.dirac (chain x) _ = 0
  rw [Measure.dirac_apply' _ meas_repeat]
  simp only [indicator_apply_eq_zero]
  rintro ⟨i, j, hne, h⟩
  exact absurd (hx h) hne

theorem extremal_dirac {C} (ω : Om) (h : C (dir ω)) : ExtremalIn C (dir ω) := by
  refine ⟨h, ?_⟩
  have key : ∀ (ν ρ : ProbabilityMeasure Om) (a b : NNReal), 0 < a →
      Measure.dirac ω = a • (ν : Measure Om) + b • (ρ : Measure Om) → ν = dir ω := by
    intro ν ρ a b ha e
    have hs : MeasurableSet ({ω}ᶜ : Set Om) := (isClosed_singleton (x := ω)).isOpen_compl.measurableSet
    have h0 : Measure.dirac ω ({ω}ᶜ : Set Om) = 0 := by simp
    rw [e] at h0
    simp only [Measure.add_apply, Measure.smul_apply, add_eq_zero, smul_eq_zero, ha.ne',
      false_or] at h0
    apply Subtype.ext
    change (ν : Measure Om) = Measure.dirac ω
    ext E hE
    have h1 : (ν : Measure Om) {ω} = 1 := by
      have := prob_add_prob_compl (μ := (ν : Measure Om)) (isClosed_singleton (x := ω)).measurableSet
      rwa [h0.1, add_zero] at this
    by_cases hω : ω ∈ E
    · rw [Measure.dirac_apply_of_mem hω]
      exact le_antisymm prob_le_one (h1 ▸ measure_mono (singleton_subset_iff.2 hω))
    · rw [Measure.dirac_apply' _ hE, indicator_of_notMem hω]
      have hsub : E ⊆ ({ω}ᶜ : Set Om) := fun y hy (e : y = ω) => hω (e ▸ hy)
      exact measure_mono_null hsub h0.1
  intro μ₁ μ₂ _ _ a b ha hb _ e
  exact ⟨key μ₁ μ₂ a b ha e, key μ₂ μ₁ b a hb (e.trans (add_comm _ _))⟩

/-- Non-vacuity: the hypotheses AND the conclusion of the conjecture are satisfied. -/
theorem nonvacuous : ∃ μ, IsOIM μ ∧ (∃ ω, Generates ω μ) ∧ ExtremalIn IsOIM μ := by
  let x : ℕ → unitInterval := fun n => ⟨1 / ((n : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  have hx : Function.Injective x := by
    intro a b h
    have : 1 / ((a : ℝ) + 1) = 1 / ((b : ℝ) + 1) := congrArg Subtype.val h
    simpa using this
  exact ⟨_, oim_chain hx, ⟨_, gen_chain x⟩, extremal_dirac _ (oim_chain hx)⟩

theorem chain_inj : Function.Injective chain := fun x y h =>
  congrArg (fun ω : Om => ω.1.1) h

/-- Extremality is not trivially true: midpoint of two chains. -/
theorem not_extremal {x y : ℕ → unitInterval} (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : x ≠ y) : ∃ μ, IsOIM μ ∧ ¬ ExtremalIn IsOIM μ := by
  let c : NNReal := 1/2
  have hc : c + c = 1 := by simp [c]; norm_num
  have hc0 : 0 < c := by simp [c]
  let m : Measure Om := c • (dir (chain x) : Measure Om) + c • (dir (chain y) : Measure Om)
  have hm : IsProbabilityMeasure m := ⟨by
    simp only [m, Measure.add_apply, Measure.smul_apply, measure_univ, ← add_smul, hc, one_smul]⟩
  refine ⟨⟨m, hm⟩, ⟨?_, ?_⟩, ?_⟩
  · intro k B r s hB hr hs
    change m _ = m _
    simp only [m, Measure.add_apply, Measure.smul_apply, oi_chain x k B r s hB hr hs,
      oi_chain y k B r s hB hr hs]
  · change m _ = 0
    have h1 := (oim_chain hx).2
    have h2 := (oim_chain hy).2
    rw [DistinctLabels] at h1 h2
    simp only [m, Measure.add_apply, Measure.smul_apply, h1, h2, smul_zero, add_zero]
  · rintro ⟨-, H⟩
    obtain ⟨e1, e2⟩ := H _ _ (oim_chain hx) (oim_chain hy) c c hc0 hc0 hc rfl
    have e : dir (chain x) = dir (chain y) := e1.trans e2.symm
    have : Measure.dirac (chain x) = Measure.dirac (chain y) := congrArg Subtype.val e
    exact hxy (chain_inj (dirac_eq_dirac_iff.1 this))

/-! ### antichain: `ν^k(E(B))` is the proportion of `x_i ∈ B` (p. 30-31) -/
def anti (x : ℕ → unitInterval) : Om := ⟨(x, fun _ _ => false), by simp, by simp⟩

theorem anti_first (x : ℕ → unitInterval) (n : ℕ) {B : Set unitInterval} (hB : MeasurableSet B) :
    open Classical in nuMeasure (n+1) (anti x) {ω | ω.lab 0 ∈ B} =
      (Finset.univ.filter fun i : Fin (n+1) => x i ∈ B).card / ((n+1 : ℕ) : ENNReal) := by
  classical
  have hE : MeasurableSet {ω : Om | ω.lab 0 ∈ B} := (cont_lab 0).measurable hB
  have hall : ∀ s, IsLinExt (n+1) ((anti x).res (n+1)) s := by
    intro s a b h; simp [Om.res, Om.rel, anti] at h
  have hun : linExts (n+1) ((anti x).res (n+1)) = Finset.univ := by
    ext s; simp [mem_linExts, hall]
  have hterm : ∀ s (hs), (reorder (anti x) (n+1) s hs ∈ {ω : Om | ω.lab 0 ∈ B}) ↔ x (s 0) ∈ B := by
    intro s hs
    have := lift_lt s 0
    simp only [Fin.val_zero] at this
    change x (lift (n+1) s 0) ∈ B ↔ _
    rw [this]
  have e1 : ((linExts (n+1) ((anti x).res (n+1))).attach.filter
      (fun s => reorder (anti x) (n+1) s.1 (mem_linExts.1 s.2) ∈ {ω : Om | ω.lab 0 ∈ B})).card =
      (Finset.univ.filter fun s : Equiv.Perm (Fin (n+1)) => x (s 0) ∈ B).card := by
    refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter, hterm] at hs; simpa using hs.2
    · intro a _ b _ h; exact Subtype.ext h
    · intro s hs
      refine ⟨⟨s, by simp [hun]⟩, ?_, rfl⟩
      rw [Finset.mem_filter, hterm]; simpa using hs
  have e2 : (Finset.univ.filter fun s : Equiv.Perm (Fin (n+1)) => x (s 0) ∈ B).card =
      (Finset.univ.filter fun i : Fin (n+1) => x i ∈ B).card * n.factorial := by
    have : (Finset.univ.filter fun s : Equiv.Perm (Fin (n+1)) => x (s 0) ∈ B).card =
      ((Finset.univ.filter fun i : Fin (n+1) => x i ∈ B) ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Fin n)))).card := by
      refine Finset.card_equiv Equiv.Perm.decomposeFin fun s => ?_
      obtain ⟨p, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective s
      obtain ⟨i, e⟩ := p
      have : (Equiv.Perm.decomposeFin.symm (i, e)) 0 = i := Equiv.Perm.decomposeFin_symm_apply_zero i e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Equiv.apply_symm_apply, and_true, this]
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [nu_apply _ _ hE, e1, e2, hun, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_succ]
  push_cast
  exact ENNReal.mul_div_mul_right _ _ (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)

/-! ### worked example p. 15: `1 <_[3] 2`, `λ = (3,1,2)`; condition (4) reads `ABC ↦ CAB`, `2 < 3`. -/
def r3 : Fin 3 → Fin 3 → Bool := fun a b => a = 0 ∧ b = 1
def s3 : Equiv.Perm (Fin 3) := ⟨![2,0,1], ![1,2,0], by decide, by decide⟩
example : IsFinSuborder 3 r3 := by unfold IsFinSuborder; decide
example : IsLinExt 3 r3 s3 := by unfold IsLinExt; decide
example : ¬ IsLinExt 3 r3 s3⁻¹ := by unfold IsLinExt; decide
example (A B C : Set unitInterval) : (fun a => ![A,B,C] (s3 a)) = ![C,A,B] := by
  funext a; fin_cases a <;> rfl
example : (fun a b => r3 (s3 a) (s3 b)) = fun a b => decide (a = 1 ∧ b = 2) := by decide

/-! ### finer topology on a fixed labelled poset `Ω_P = X`, embedded by `ι` -/
noncomputable def push {X : Type*} [MeasurableSpace X] {ι : X → Om} (hι : Measurable ι)
    (μ : ProbabilityMeasure X) : ProbabilityMeasure Om :=
  ⟨(μ : Measure X).map ι, by
    constructor; rw [Measure.map_apply hι MeasurableSet.univ]; simp⟩

theorem push_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : X → Om} (hι : Continuous ι) (m : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (h : Tendsto m atTop (𝓝 μ)) :
    Tendsto (fun k => push hι.measurable (m k)) atTop (𝓝 (push hι.measurable μ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
  intro f
  have key : ∀ ρ : ProbabilityMeasure X, ∫ x, f x ∂(push hι.measurable ρ : Measure Om) =
      ∫ x, f (ι x) ∂(ρ : Measure X) := fun ρ =>
    integral_map hι.measurable.aemeasurable f.continuous.aestronglyMeasurable
  simp only [key]
  exact h (f.compContinuous ⟨ι, hι⟩)

/-- Conjecture 7.7 implies the version stated on any space `X = Ω_P` whose topology is finer than
the one induced from `Om` (weak convergence tested on more functions). -/
theorem conj_on_fixed_poset (H : ∀ μ : ProbabilityMeasure Om, IsOIM μ → (∃ ω, Generates ω μ) → ExtremalIn IsOIM μ) {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι : X → Om} (hι : Continuous ι) (he : MeasurableEmbedding ι)
    (ω : Om) (m : ℕ → ProbabilityMeasure X) (hm : ∀ k, push hι.measurable (m k) = nu k ω)
    (μ : ProbabilityMeasure X) (h : Tendsto m atTop (𝓝 μ)) (hμ : IsOIM (push hι.measurable μ))
    (μ₁ μ₂ : ProbabilityMeasure X) (h1 : IsOIM (push hι.measurable μ₁))
    (h2 : IsOIM (push hι.measurable μ₂)) (a b : NNReal) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (e : (μ : Measure X) = a • (μ₁ : Measure X) + b • (μ₂ : Measure X)) : μ₁ = μ ∧ μ₂ = μ := by
  have hg : Generates ω (push hι.measurable μ) := by
    have := push_tendsto hι m μ h
    simp only [hm] at this
    exact this
  have inj : ∀ ρ σ : ProbabilityMeasure X, push hι.measurable ρ = push hι.measurable σ → ρ = σ := by
    intro ρ σ h
    have h' : (ρ : Measure X).map ι = (σ : Measure X).map ι := congrArg Subtype.val h
    apply Subtype.ext
    change (ρ : Measure X) = σ
    rw [← he.comap_map (ρ : Measure X), h', he.comap_map]
  have e' : (push hι.measurable μ : Measure Om) =
      a • (push hι.measurable μ₁ : Measure Om) + b • (push hι.measurable μ₂ : Measure Om) := by
    change (μ : Measure X).map ι = a • (μ₁ : Measure X).map ι + b • (μ₂ : Measure X).map ι
    ext E hE
    simp only [Measure.map_apply hι.measurable hE, Measure.add_apply, Measure.smul_apply, e]
  obtain ⟨p, q⟩ := (H _ hμ ⟨ω, hg⟩).2 _ _ h1 h2 a b ha hb hab e'
  exact ⟨inj _ _ p, inj _ _ q⟩

end BL.Fid
