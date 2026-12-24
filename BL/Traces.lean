module

public import BL.Vershik

/-!
# Vershik's conjecture in terms of traces

The normalized traces of the AF-algebra with Bratteli diagram `Γ(P)` are given by their values on
the minimal projections of the finite-dimensional blocks. They correspond to the functions `φ ≥ 0`
on the vertices of `Γ(P)` with `φ(∅) = 1` and `φ(D) = ∑ φ(D')`, where `D'` runs through the
vertices that follow `D`; weak convergence of traces is pointwise convergence of `φ`, and the
indecomposable traces are the extreme points. Theorem `vershik_conjecture1_traces` states that these
extreme points form a closed set. The statement does not mention measures or paths.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL

open Classical

section
variable {P : Type*} [PartialOrder P]

lemma edge_finite (hP : LocallyFinitePoset P) (D : Vtx P) : {D' | Edge D D'}.Finite := by
  refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine (hP.finite_level (D.1.card + 1)).subset ?_
  rintro _ ⟨D', h, rfl⟩
  exact ⟨D'.2, h.2⟩

/-- The finite set of the vertices that follow `D`. -/
noncomputable def nxt (hP : LocallyFinitePoset P) (D : Vtx P) : Finset (Vtx P) :=
  (edge_finite hP D).toFinset

lemma mem_nxt {hP : LocallyFinitePoset P} {D D' : Vtx P} : D' ∈ nxt hP D ↔ Edge D D' := by
  simp [nxt]

lemma harmonic_iff (hP : LocallyFinitePoset P) (φ : Vtx P → ℝ) (D : Vtx P) :
    ∑ᶠ (D' : Vtx P) (_ : Edge D D'), φ D' = ∑ D' ∈ nxt hP D, φ D' :=
  finsum_mem_eq_finite_toFinset_sum _ (edge_finite hP D)

/-! ### Paths through given vertices -/

/-- The graph `Γ(P)` has no final vertex. -/
lemma exists_edge (hP : LocallyFinitePoset P) (D : Vtx P) : ∃ D', Edge D D' := by
  have := hP.infinite
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset D.1
  have hf : {y | y ≤ x ∧ y ∉ D.1}.Finite := (hP.finite_Iic x).subset fun y hy => hy.1
  obtain ⟨y, hy⟩ := hf.exists_minimal ⟨x, le_rfl, hx⟩
  refine ⟨⟨insert y D.1, ?_⟩, Finset.subset_insert _ _, Finset.card_insert_of_notMem hy.1.2⟩
  intro a b hba ha
  simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at ha ⊢
  rcases ha with rfl | ha
  · by_cases hb : b ∈ D.1
    · exact Or.inr hb
    · exact Or.inl (le_antisymm hba (hy.2 ⟨hba.trans hy.1.1, hb⟩ hba))
  · exact Or.inr (D.2 hba ha)

/-- The vertex of level `n` of a path. -/
def Path.vtx (p : Path P) (n : ℕ) : Vtx P := ⟨p.1 n, (p.2 n).1⟩

lemma Path.vtx_edge (p : Path P) (n : ℕ) : Edge (p.vtx n) (p.vtx (n + 1)) :=
  ⟨(p.2 n).2.2, by rw [Path.vtx, Path.vtx, (p.2 _).2.1, (p.2 _).2.1]⟩

/-- An initial segment, followed by an edge, extends to an infinite path. -/
lemma exists_extend (hP : LocallyFinitePoset P) (p : Path P) (N : ℕ) (D : Vtx P)
    (hD : Edge (p.vtx N) D) : ∃ q ∈ cyl p N, q.vtx (N + 1) = D := by
  choose f hf using exists_edge hP
  let g : ℕ → Vtx P := fun n => if n ≤ N then p.vtx n else f^[n - (N + 1)] D
  have hg : ∀ n, Edge (g n) (g (n + 1)) := by
    intro n
    rcases lt_trichotomy n N with h | rfl | h
    · simp only [g, ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]; exact p.vtx_edge n
    · simp only [g, le_refl, ite_true, ite_eq_right (not_le.2 (Nat.lt_succ_self n)), Nat.sub_self,
        Function.iterate_zero, id]
      exact hD
    · have e : n + 1 - (N + 1) = (n - (N + 1)) + 1 := by omega
      simp only [g, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 (h.trans (Nat.lt_succ_self n))), e,
        Function.iterate_succ_apply']
      exact hf _
  have hc : ∀ n, (g n).1.card = n := by
    intro n
    induction n with
    | zero => simp only [g, Nat.zero_le, ite_true]; exact (p.2 0).2.1
    | succ n ih => rw [(hg n).2, ih]
  refine ⟨⟨fun n => (g n).1, fun n => ⟨(g n).2, hc n, (hg n).1⟩⟩, fun i hi => ?_, ?_⟩
  · change (g i).1 = _
    simp only [g, ite_eq_left hi]; rfl
  · change g (N + 1) = D
    simp [g]

lemma exists_path (hP : LocallyFinitePoset P) : Nonempty (Path P) := by
  choose f hf using exists_edge hP
  let g : ℕ → Vtx P := fun n => f^[n] Vtx.empty
  have hg : ∀ n, Edge (g n) (g (n + 1)) := fun n => by
    simp only [g, Function.iterate_succ_apply']; exact hf _
  have hc : ∀ n, (g n).1.card = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [(hg n).2, ih]
  exact ⟨⟨fun n => (g n).1, fun n => ⟨(g n).2, hc n, (hg n).1⟩⟩⟩

/-- Every vertex lies on an infinite path. -/
lemma exists_through (hP : LocallyFinitePoset P) :
    ∀ (n : ℕ) (D : Vtx P), D.1.card = n → ∃ p : Path P, p.vtx n = D := by
  intro n
  induction n with
  | zero =>
    intro D hD
    obtain ⟨p⟩ := exists_path hP
    refine ⟨p, Subtype.ext ?_⟩
    rw [Finset.card_eq_zero.1 hD]; exact Finset.card_eq_zero.1 (p.2 0).2.1
  | succ n ih =>
    intro D hD
    have hne : D.1.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx⟩ := D.1.exists_maximal hne
    have hl : IsLowerSet ((D.1.erase x : Finset P) : Set P) := by
      intro a b hba ha
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_singleton_iff] at ha ⊢
      refine ⟨D.2 hba ha.1, ?_⟩
      rintro rfl
      exact ha.2 (le_antisymm (hx.2 ha.1 hba) hba)
    have hcard : (D.1.erase x).card = n := by rw [Finset.card_erase_of_mem hx.1, hD]; rfl
    obtain ⟨p, hp⟩ := ih ⟨D.1.erase x, hl⟩ hcard
    obtain ⟨q, -, hq⟩ := exists_extend hP p n D (by
      rw [hp]; exact ⟨Finset.erase_subset _ _, by rw [hD, hcard]⟩)
    exact ⟨q, hq⟩

/-! ### Cylinders -/

lemma cyl_eq_of_mem {p q : Path P} {n : ℕ} (h : q ∈ cyl p n) : cyl q n = cyl p n := by
  ext r
  exact ⟨fun hr i hi => (hr i hi).trans (h i hi), fun hr i hi => (hr i hi).trans (h i hi).symm⟩

lemma cyl_anti (p : Path P) {m n : ℕ} (h : m ≤ n) : cyl p n ⊆ cyl p m :=
  fun _ hr i hi => hr i (hi.trans h)

lemma isClopen_cyl (p : Path P) (n : ℕ) : IsClopen (cyl p n) := by
  let _ : TopologicalSpace (Finset P) := ⊥
  have : DiscreteTopology (Finset P) := ⟨rfl⟩
  have e : cyl p n = ⋂ i ∈ Finset.range (n + 1), (fun q : Path P => q.1 i) ⁻¹' {p.1 i} := by
    ext q
    simp only [cyl, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff, Finset.mem_range,
      Nat.lt_succ_iff]
  rw [e]
  exact isClopen_biInter_finset fun i _ => (isClopen_discrete _).preimage (Path.cont_vertex i)

lemma meas_cyl (p : Path P) (n : ℕ) : MeasurableSet (cyl p n) :=
  (isClopen_cyl p n).isOpen.measurableSet

lemma cyl_basis : TopologicalSpace.IsTopologicalBasis {C : Set (Path P) | ∃ p n, C = cyl p n} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun p U hp hU => ?_
  · rintro _ ⟨p, n, rfl⟩; exact (isClopen_cyl p n).isOpen
  · let _ : TopologicalSpace (Finset P) := ⊥
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hV _ hp
    refine ⟨cyl p (I.sup id), ⟨p, _, rfl⟩, fun _ _ => rfl, fun q hq => hI fun i hi => ?_⟩
    rw [hq i (Finset.le_sup (f := id) hi)]; exact (hu i hi).2

lemma cyl_pi : IsPiSystem {C : Set (Path P) | ∃ p n, C = cyl p n} := by
  rintro _ ⟨p, n, rfl⟩ _ ⟨q, m, rfl⟩ ⟨r, hr1, hr2⟩
  refine ⟨r, max n m, ?_⟩
  rw [← cyl_eq_of_mem hr1, ← cyl_eq_of_mem hr2]
  ext s
  refine ⟨fun h i hi => ?_, fun h => ⟨cyl_anti r (le_max_left _ _) h, cyl_anti r (le_max_right _ _) h⟩⟩
  rcases le_max_iff.1 hi with h' | h'
  · exact h.1 i h'
  · exact h.2 i h'

/-- A finite measure on paths is determined by the masses of the cylinders. -/
lemma ext_cyl (hP : LocallyFinitePoset P) {μ ν : Measure (Path P)} [IsFiniteMeasure μ]
    (h : ∀ p n, μ (cyl p n) = ν (cyl p n)) : μ = ν := by
  have := hP.countable
  obtain ⟨c, hc⟩ := exists_label (P := P)
  have : SecondCountableTopology (Path P) := (enc_emb hP hc).isEmbedding.secondCountableTopology
  refine ext_of_generate_finite _ ?_ cyl_pi ?_ ?_
  · rw [BorelSpace.measurable_eq (α := Path P)]; exact cyl_basis.borel_eq_generateFrom
  · rintro _ ⟨p, n, rfl⟩; exact h p n
  · obtain ⟨p⟩ := exists_path hP
    have e : cyl p 0 = univ := eq_univ_of_forall fun q i hi => by
      obtain rfl := Nat.le_zero.1 hi
      rw [Finset.card_eq_zero.1 (p.2 0).2.1, Finset.card_eq_zero.1 (q.2 0).2.1]
    rw [← e]; exact h p 0

/-- Splitting a cylinder along the next vertex. -/
lemma cyl_split (hP : LocallyFinitePoset P) (μ : Measure (Path P)) (p : Path P) (n : ℕ)
    (e : Vtx P → Path P) (he : ∀ D ∈ nxt hP (p.vtx n), e D ∈ cyl p n ∧ (e D).vtx (n + 1) = D) :
    μ (cyl p n) = ∑ D ∈ nxt hP (p.vtx n), μ (cyl (e D) (n + 1)) := by
  rw [← measure_biUnion_finset]
  · congr 1
    ext q
    simp only [mem_iUnion]
    constructor
    · intro hq
      have hv : q.vtx n = p.vtx n := Subtype.ext (hq n le_rfl)
      have hm : q.vtx (n + 1) ∈ nxt hP (p.vtx n) := mem_nxt.2 (hv ▸ q.vtx_edge n)
      refine ⟨q.vtx (n + 1), hm, fun i hi => ?_⟩
      rcases Nat.le_succ_iff.1 hi with h | rfl
      · exact (hq i h).trans ((he _ hm).1 i h).symm
      · exact (congrArg Subtype.val (he _ hm).2).symm
    · rintro ⟨D, hD, hq⟩ i hi
      exact (hq i (by omega)).trans ((he D hD).1 i hi)
  · intro D hD D' hD' hne
    refine disjoint_left.2 fun q h1 h2 => hne ?_
    rw [← (he D hD).2, ← (he D' hD').2]
    exact Subtype.ext ((h1 _ le_rfl).symm.trans (h2 _ le_rfl))
  · exact fun D _ => (meas_cyl _ _)

/-! ### From central measures to traces -/

/-- The trace of a central measure: the probability of any given path from `∅` to `D`. -/
noncomputable def theta (hP : LocallyFinitePoset P) (μ : ProbabilityMeasure (Path P)) (D : Vtx P) : ℝ :=
  (μ : Measure (Path P)).real (cyl (exists_through hP _ D rfl).choose D.1.card)

lemma theta_eq (hP : LocallyFinitePoset P) {μ : ProbabilityMeasure (Path P)}
    (hμ : Central (μ : Measure (Path P))) (p : Path P) (n : ℕ) :
    theta hP μ (p.vtx n) = (μ : Measure (Path P)).real (cyl p n) := by
  have h := (exists_through hP _ (p.vtx n) rfl).choose_spec
  have hn : (p.vtx n).1.card = n := (p.2 n).2.1
  unfold theta Measure.real
  congr 1
  refine Eq.trans (hμ _ _ p ?_) (by rw [hn])
  refine (congrArg Subtype.val h).trans ?_
  rw [hn]; rfl

lemma theta_trace (hP : LocallyFinitePoset P) {μ : ProbabilityMeasure (Path P)}
    (hμ : Central (μ : Measure (Path P))) : IsTrace (theta hP μ) := by
  refine ⟨fun D => measureReal_nonneg, ?_, fun D => ?_⟩
  · obtain ⟨p, hp⟩ := exists_through hP 0 Vtx.empty rfl
    rw [← hp, theta_eq hP hμ]
    have e : cyl p 0 = univ := eq_univ_of_forall fun q i hi => by
      obtain rfl := Nat.le_zero.1 hi
      rw [Finset.card_eq_zero.1 (p.2 0).2.1, Finset.card_eq_zero.1 (q.2 0).2.1]
    rw [e]; simp
  · obtain ⟨p, hp⟩ := exists_through hP _ D rfl
    rw [harmonic_iff hP]
    have hex : ∀ D', ∃ q : Path P, D' ∈ nxt hP (p.vtx D.1.card) →
        q ∈ cyl p D.1.card ∧ q.vtx (D.1.card + 1) = D' := fun D' => by
      by_cases h : D' ∈ nxt hP (p.vtx D.1.card)
      · obtain ⟨q, h1, h2⟩ := exists_extend hP p _ D' (mem_nxt.1 h)
        exact ⟨q, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨p, fun h' => absurd h' h⟩
    choose e he using hex
    have := congrArg ENNReal.toReal (cyl_split hP (μ : Measure (Path P)) p _ e he)
    rw [ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, hp] at this
    conv_lhs => rw [← hp]
    rw [theta_eq hP hμ]
    refine this.trans (Finset.sum_congr rfl fun D' hD' => ?_)
    conv_rhs => rw [← (he D' (hp.symm ▸ hD')).2]
    exact (theta_eq hP hμ _ _).symm

lemma theta_inj (hP : LocallyFinitePoset P) {μ ν : ProbabilityMeasure (Path P)}
    (hμ : Central (μ : Measure (Path P))) (hν : Central (ν : Measure (Path P)))
    (h : theta hP μ = theta hP ν) : μ = ν := by
  have i1 : IsFiniteMeasure (μ : Measure (Path P)) := inferInstance
  refine Subtype.ext (@ext_cyl _ _ hP _ _ i1 fun p n => ?_)
  have := congrFun h (p.vtx n)
  rw [theta_eq hP hμ, theta_eq hP hν] at this
  have i2 : IsFiniteMeasure (ν : Measure (Path P)) := inferInstance
  exact (ENNReal.toReal_eq_toReal_iff' (@measure_ne_top _ _ _ i1 _) (@measure_ne_top _ _ _ i2 _)).1 this

lemma continuous_theta (hP : LocallyFinitePoset P) : Continuous (theta hP) := by
  have := hP.countable
  obtain ⟨c, hc⟩ := exists_label (P := P)
  have : TopologicalSpace.MetrizableSpace (Path P) := (enc_emb hP hc).isEmbedding.metrizableSpace
  refine continuous_pi fun D => continuous_iff_continuousAt.2 fun μ => ?_
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (tendsto_id (α := ProbabilityMeasure (Path P)) (x := 𝓝 μ))
    (E := cyl (exists_through hP _ D rfl).choose D.1.card) (by rw [(isClopen_cyl _ _).frontier_eq]; simp)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-! ### From traces to central measures -/

section Surj
variable (hP : LocallyFinitePoset P) (w : Vtx P → ENNReal) (e : Path P → ℕ → Vtx P → Path P)

/-- The mass `w` of the vertices, spread along the paths which follow `p` up to level `n`, and
stopped after `m` more steps. -/
noncomputable def spread : ℕ → ℕ → Path P → Measure (Path P)
  | 0, n, p => w (p.vtx n) • Measure.dirac p
  | m + 1, n, p => ∑ D ∈ nxt hP (p.vtx n), spread m (n + 1) (e p n D)

variable (hw : ∀ D, w D = ∑ D' ∈ nxt hP D, w D')
  (he : ∀ p n, ∀ D ∈ nxt hP (p.vtx n), e p n D ∈ cyl p n ∧ (e p n D).vtx (n + 1) = D)
include hw he

lemma spread_univ : ∀ m n p, spread hP w e m n p univ = w (p.vtx n) := by
  intro m
  induction m with
  | zero => intro n p; simp [spread]
  | succ m ih =>
    intro n p
    rw [spread, sum_apply, hw]
    exact Finset.sum_congr rfl fun D hD => by rw [ih, (he p n D hD).2]

omit hw in
lemma spread_compl : ∀ m n p, spread hP w e m n p (cyl p n)ᶜ = 0 := by
  intro m
  induction m with
  | zero =>
    intro n p
    rw [spread, smul_apply, Measure.dirac_apply' _ (meas_cyl p n).compl]
    simp [cyl]
  | succ m ih =>
    intro n p
    rw [spread, sum_apply]
    refine Finset.sum_eq_zero fun D hD => measure_mono_null ?_ (ih (n + 1) (e p n D))
    refine compl_subset_compl.2 ((cyl_anti _ (Nat.le_succ n)).trans ?_)
    rw [cyl_eq_of_mem (he p n D hD).1]

lemma spread_cyl : ∀ m n p q k, q ∈ cyl p n → n ≤ k → k ≤ n + m →
    spread hP w e m n p (cyl q k) = w (q.vtx k) := by
  intro m
  have base : ∀ m n p q, q ∈ cyl p n → spread hP w e m n p (cyl q n) = w (q.vtx n) := by
    intro m n p q hq
    have h1 := measure_add_measure_compl (μ := spread hP w e m n p) (meas_cyl p n)
    rw [spread_compl hP w e he, add_zero, spread_univ hP w e hw he] at h1
    rw [cyl_eq_of_mem hq, h1]
    congr 1; exact Subtype.ext (hq n le_rfl).symm
  induction m with
  | zero =>
    intro n p q k hq h1 h2
    obtain rfl : k = n := by omega
    exact base 0 k p q hq
  | succ m ih =>
    intro n p q k hq h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · exact base _ _ p q hq
    have hv : q.vtx n = p.vtx n := Subtype.ext (hq n le_rfl)
    have hm : q.vtx (n + 1) ∈ nxt hP (p.vtx n) := mem_nxt.2 (hv ▸ q.vtx_edge n)
    rw [spread, sum_apply, Finset.sum_eq_single_of_mem _ hm]
    · refine ih _ _ q k (fun i hi => ?_) h1 (by omega)
      rcases Nat.le_succ_iff.1 hi with h | rfl
      · exact (hq i h).trans ((he p n _ hm).1 i h).symm
      · exact (congrArg Subtype.val (he p n _ hm).2).symm
    · intro D hD hne
      refine measure_mono_null (t := (cyl (e p n D) (n + 1))ᶜ) (fun r hr hr' => hne ?_)
        (spread_compl hP w e he m (n + 1) (e p n D))
      rw [← (he p n D hD).2]
      exact Subtype.ext ((hr' _ le_rfl).symm.trans (hr _ h1))

end Surj

/-- Every trace comes from a central measure. -/
lemma theta_surj (hP : LocallyFinitePoset P) {φ : Vtx P → ℝ} (hφ : IsTrace φ) :
    ∃ μ : ProbabilityMeasure (Path P), Central (μ : Measure (Path P)) ∧ theta hP μ = φ := by
  have := hP.countable
  have := compactSpace_path hP
  obtain ⟨c, hc⟩ := exists_label (P := P)
  have : TopologicalSpace.MetrizableSpace (Path P) := (enc_emb hP hc).isEmbedding.metrizableSpace
  let w : Vtx P → ENNReal := fun D => ENNReal.ofReal (φ D)
  have hw : ∀ D, w D = ∑ D' ∈ nxt hP D, w D' := fun D => by
    simp only [w]
    rw [← ENNReal.ofReal_sum_of_nonneg fun D' _ => hφ.nonneg D', ← harmonic_iff hP, ← hφ.harmonic]
  have hex : ∀ (p : Path P) n D, ∃ q : Path P, D ∈ nxt hP (p.vtx n) →
      q ∈ cyl p n ∧ q.vtx (n + 1) = D := fun p n D => by
    by_cases h : D ∈ nxt hP (p.vtx n)
    · obtain ⟨q, h1, h2⟩ := exists_extend hP p _ D (mem_nxt.1 h)
      exact ⟨q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨p, fun h' => absurd h' h⟩
  choose e he using hex
  obtain ⟨p₀⟩ := exists_path hP
  have h0 : ∀ q : Path P, q ∈ cyl p₀ 0 := fun q i hi => by
    obtain rfl := Nat.le_zero.1 hi
    rw [Finset.card_eq_zero.1 (p₀.2 0).2.1, Finset.card_eq_zero.1 (q.2 0).2.1]
  have hempty : p₀.vtx 0 = Vtx.empty := Subtype.ext (Finset.card_eq_zero.1 (p₀.2 0).2.1)
  let κ : ℕ → ProbabilityMeasure (Path P) := fun N => ⟨spread hP w e N 0 p₀, ⟨by
    rw [spread_univ hP w e hw he, hempty]; simp [w, hφ.empty]⟩⟩
  have hκ : ∀ N q k, k ≤ N → (κ N : Measure (Path P)) (cyl q k) = w (q.vtx k) := fun N q k hk =>
    spread_cyl hP w e hw he N 0 p₀ q k (h0 q) (Nat.zero_le _) (by omega)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨μ, hμ⟩ : ∃ μ, Tendsto κ U (𝓝 μ) := ⟨_, (U.map κ).le_nhds_lim⟩
  have hcyl : ∀ q k, (μ : Measure (Path P)) (cyl q k) = w (q.vtx k) := fun q k => by
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ (E := cyl q k)
      (by rw [(isClopen_cyl _ _).frontier_eq]; simp)
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU (eventually_ge_atTop k)] with N hN
    exact (hκ N q k hN).symm
  have hcen : Central (μ : Measure (Path P)) := fun n p q h => by
    rw [hcyl, hcyl, show p.vtx n = q.vtx n from Subtype.ext h]
  refine ⟨μ, hcen, funext fun D => ?_⟩
  obtain ⟨p, hp⟩ := exists_through hP _ D rfl
  conv_lhs => rw [← hp]
  rw [theta_eq hP hcen, Measure.real, hcyl, hp]
  exact ENNReal.toReal_ofReal (hφ.nonneg D)

/-! ### Vershik's conjecture for traces -/

lemma theta_comb (hP : LocallyFinitePoset P) {μ μ₁ μ₂ : ProbabilityMeasure (Path P)} {a b : NNReal}
    (h : (μ : Measure (Path P)) = a • (μ₁ : Measure (Path P)) + b • (μ₂ : Measure (Path P))) :
    theta hP μ = (a : ℝ) • theta hP μ₁ + (b : ℝ) • theta hP μ₂ := by
  funext D
  simp only [theta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]

theorem extreme_traces_eq (hP : LocallyFinitePoset P) :
    extremePoints ℝ {φ : Vtx P → ℝ | IsTrace φ} =
      theta hP '' {μ : ProbabilityMeasure (Path P) | ErgodicCentral μ} := by
  ext φ
  rw [mem_extremePoints]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨μ, hc, rfl⟩ := theta_surj hP h1
    refine ⟨μ, ⟨hc, fun μ₁ μ₂ c1 c2 a b ha hb hab h => ?_⟩, rfl⟩
    have := h2 _ (theta_trace hP c1) _ (theta_trace hP c2)
      ⟨a, b, ha, hb, by exact_mod_cast hab, (theta_comb hP h).symm⟩
    exact ⟨theta_inj hP c1 hc this.1, theta_inj hP c2 hc this.2⟩
  · rintro ⟨μ, ⟨hc, h⟩, rfl⟩
    refine ⟨theta_trace hP hc, fun φ₁ h1 φ₂ h2 ⟨a, b, ha, hb, hab, e⟩ => ?_⟩
    obtain ⟨μ₁, c1, rfl⟩ := theta_surj hP h1
    obtain ⟨μ₂, c2, rfl⟩ := theta_surj hP h2
    let a' : NNReal := ⟨a, ha.le⟩
    let b' : NNReal := ⟨b, hb.le⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    let ν : ProbabilityMeasure (Path P) :=
      ⟨a' • (μ₁ : Measure (Path P)) + b' • (μ₂ : Measure (Path P)), ⟨by
        rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
          ← add_smul, hab', one_smul]⟩⟩
    have hν : Central (ν : Measure (Path P)) := fun n p q hpq => by
      change (a' • (μ₁ : Measure (Path P)) + b' • (μ₂ : Measure (Path P))) _ =
        (a' • (μ₁ : Measure (Path P)) + b' • (μ₂ : Measure (Path P))) _
      rw [add_apply, smul_apply, smul_apply, add_apply,
        smul_apply, smul_apply, c1 n p q hpq, c2 n p q hpq]
    have hμν : μ = ν := theta_inj hP hc hν (by
      rw [theta_comb hP (μ := ν) (a := a') (b := b') rfl]; exact e.symm)
    have := h μ₁ μ₂ c1 c2 a' b' ha hb hab' (congrArg
      (fun ρ : ProbabilityMeasure (Path P) => (ρ : Measure (Path P))) hμν)
    rw [this.1, this.2]; exact ⟨rfl, rfl⟩

/-- **Vershik's Conjecture 1** (arXiv:1304.2193), in terms of traces, for the graph of the finite
down-sets of any poset `P` as above: the extreme normalized traces form a set that is closed for
pointwise convergence. -/
theorem vershik_conjecture1_traces (hP : LocallyFinitePoset P) :
    IsClosed (extremePoints ℝ {φ : Vtx P → ℝ | IsTrace φ}) := by
  have := hP.countable
  have := compactSpace_path hP
  obtain ⟨c, hc⟩ := exists_label (P := P)
  have : T2Space (Path P) := (enc_emb hP hc).isEmbedding.t2Space
  rw [extreme_traces_eq hP]
  exact ((vershik_conjecture1 hP).isCompact.image (continuous_theta hP)).isClosed

end

/-! ### The Young graphs of all dimensions -/

/-- The poset `ℕ^d`, `d ≥ 1`, whose graph `Γ(ℕ^d)` is the `d`-dimensional Young graph, satisfies the
hypotheses. -/
theorem young_locallyFinite (d : ℕ) (hd : 1 ≤ d) : LocallyFinitePoset (Fin d → ℕ) where
  infinite := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  finite_Iic x := finite_Iic x
  finite_level n := by
    let B : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.range n
    refine (B.powerset.finite_toSet).subset ?_
    rintro D ⟨hD, hc⟩
    refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => Fintype.mem_piFinset.2 fun i => ?_)
    have h : (Finset.range (x i + 1)).image (fun j => Function.update x i j) ⊆ D := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      refine hD (fun l => ?_) hx
      by_cases hl : l = i
      · subst hl; simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      · simp [hl]
    have h2 := Finset.card_le_card h
    rw [Finset.card_image_of_injective _ (Function.update_injective x i), Finset.card_range, hc] at h2
    exact Finset.mem_range.2 h2

/-- Vershik's Conjecture 1 for the `d`-dimensional Young graph. -/
theorem vershik_conjecture1_young (d : ℕ) (hd : 1 ≤ d) :
    IsClosed (extremePoints ℝ {φ : Vtx (Fin d → ℕ) → ℝ | IsTrace φ}) :=
  vershik_conjecture1_traces (young_locallyFinite d hd)

end BL
