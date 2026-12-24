module

public import BL.Closed

/-!
# Vershik's conjecture on central measures

`P` is an infinite poset in which every element is above finitely many others, with finitely many
down-sets of each finite size. `Path P` is the space of infinite paths from `∅` in the graph
`Γ(P)` of the finite down-sets of `P`. Corollary 1.5: the ergodic central measures on `Path P` form
a weakly closed set, and they are the weak limits of uniform random paths to vertices whose levels
tend to infinity. This is Conjecture 1 of A. Vershik, arXiv:1304.2193, in terms of central measures.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL

open Classical

/-! ### Infinite paths in the graph of finite down-sets -/

section Path
variable (P : Type*) [PartialOrder P]

variable {P}

lemma Path.exists_elt (p : Path P) (n : ℕ) :
    ∃ x, x ∉ p.1 n ∧ ∀ y, y ∈ p.1 (n + 1) ↔ y ∈ p.1 n ∨ y = x := by
  obtain ⟨h1, h2, h3⟩ := p.2 n
  have hc : (p.1 (n + 1) \ p.1 n).card = 1 := by
    rw [Finset.card_sdiff_of_subset h3, h2, (p.2 (n + 1)).2.1]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
  have hm : ∀ y, (y ∈ p.1 (n + 1) ∧ y ∉ p.1 n) ↔ y = x := fun y => by
    rw [← Finset.mem_sdiff, hx, Finset.mem_singleton]
  refine ⟨x, ((hm x).2 rfl).2, fun y => ⟨fun h => ?_, ?_⟩⟩
  · by_cases hy : y ∈ p.1 n
    · exact Or.inl hy
    · exact Or.inr ((hm y).1 ⟨h, hy⟩)
  · rintro (h | rfl)
    · exact h3 h
    · exact ((hm y).2 rfl).1

/-- The `n`-th element added along a path. -/
noncomputable def Path.elt (p : Path P) (n : ℕ) : P := (p.exists_elt n).choose

lemma Path.elt_notMem (p : Path P) (n : ℕ) : p.elt n ∉ p.1 n := (p.exists_elt n).choose_spec.1

lemma Path.mem_succ (p : Path P) (n : ℕ) (y : P) : y ∈ p.1 (n + 1) ↔ y ∈ p.1 n ∨ y = p.elt n :=
  (p.exists_elt n).choose_spec.2 y

lemma Path.mem_iff (p : Path P) (n : ℕ) (y : P) : y ∈ p.1 n ↔ ∃ i < n, p.elt i = y := by
  induction n with
  | zero => simp [Finset.card_eq_zero.1 (p.2 0).2.1]
  | succ n ih =>
    rw [p.mem_succ, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h.symm⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact Or.inl ⟨i, h', h⟩
      · exact Or.inr h.symm

lemma Path.elt_inj (p : Path P) : Function.Injective p.elt := by
  have key : ∀ i j, i < j → p.elt i ≠ p.elt j := fun i j hij h =>
    p.elt_notMem j ((p.mem_iff j _).2 ⟨i, hij, h⟩)
  intro i j h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key _ _ h1)
  · exact h1
  · exact absurd h.symm (key _ _ h1)

lemma Path.elt_down (p : Path P) {j : ℕ} {y : P} (h : y ≤ p.elt j) : ∃ i ≤ j, p.elt i = y := by
  have h1 : p.elt j ∈ p.1 (j + 1) := (p.mem_iff _ _).2 ⟨j, by omega, rfl⟩
  obtain ⟨i, hi, e⟩ := (p.mem_iff _ _).1 ((p.2 (j + 1)).1 h h1)
  exact ⟨i, by omega, e⟩

lemma Path.elt_lt (p : Path P) {i j : ℕ} (h : p.elt i < p.elt j) : i < j := by
  obtain ⟨l, hl, e⟩ := p.elt_down h.le
  rw [p.elt_inj e] at hl
  exact lt_of_le_of_ne hl fun e => h.ne (congrArg p.elt e)

lemma Path.ext_elt {p q : Path P} (h : ∀ i, p.elt i = q.elt i) : p = q := by
  refine Subtype.ext (funext fun n => Finset.ext fun y => ?_)
  rw [p.mem_iff, q.mem_iff]; simp only [h]

/-- Two paths have the same first vertices iff they add the same first elements. -/
lemma Path.prefix_iff (p q : Path P) (n : ℕ) :
    (∀ i ≤ n, q.1 i = p.1 i) ↔ ∀ i < n, q.elt i = p.elt i := by
  constructor
  · intro h i hi
    have h1 : q.elt i ∈ p.1 (i + 1) := by
      rw [← h (i + 1) hi, q.mem_succ]; exact Or.inr rfl
    rcases (p.mem_succ _ _).1 h1 with h2 | h2
    · rw [← h i hi.le] at h2; exact absurd h2 (q.elt_notMem i)
    · exact h2
  · intro h i hi
    ext y
    rw [p.mem_iff, q.mem_iff]
    exact exists_congr fun j => and_congr_right fun hj => by rw [h j (by omega)]

/-- The path which adds the elements `x 0, x 1, …`. -/
noncomputable def Path.ofSeq (x : ℕ → P) (h1 : Function.Injective x) (h2 : ∀ i j, x i < x j → i < j)
    (h3 : ∀ j y, y < x j → ∃ i, x i = y) : Path P :=
  ⟨fun n => (Finset.range n).image x, fun n => by
    refine ⟨fun a b hba ha => ?_, ?_, ?_⟩
    · simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at ha ⊢
      obtain ⟨j, hj, rfl⟩ := ha
      rcases hba.eq_or_lt with rfl | h
      · exact ⟨j, hj, rfl⟩
      · obtain ⟨i, rfl⟩ := h3 j b h
        exact ⟨i, (h2 _ _ h).trans hj, rfl⟩
    · rw [Finset.card_image_of_injective _ h1, Finset.card_range]
    · exact Finset.image_subset_image (Finset.range_subset_range.2 (by omega))⟩

lemma Path.elt_ofSeq (x : ℕ → P) (h1) (h2) (h3) (i : ℕ) : (Path.ofSeq x h1 h2 h3).elt i = x i := by
  set p := Path.ofSeq x h1 h2 h3
  have hm : ∀ n y, y ∈ p.1 n ↔ ∃ i < n, x i = y := fun n y => by
    change y ∈ (Finset.range n).image x ↔ _
    simp
  have a : p.elt i ∈ p.1 (i + 1) := (p.mem_succ _ _).2 (Or.inr rfl)
  obtain ⟨j, hj, e⟩ := (hm _ _).1 a
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
  · exact absurd ((hm _ _).2 ⟨j, h, e⟩) (p.elt_notMem i)
  · exact e.symm

/-! ### Paths as outcomes -/

/-- A path as an outcome: the element `x` carries the label `c x`. -/
noncomputable def enc (c : P → unitInterval) (p : Path P) : Om :=
  mkOm (fun i => c (p.elt i)) (fun i j => decide (p.elt i < p.elt j))
    ⟨fun _ _ h => p.elt_lt (of_decide_eq_true h), fun _ _ _ h1 h2 =>
      decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))⟩

lemma enc_lab (c : P → unitInterval) (p : Path P) (i : ℕ) : (enc c p).lab i = c (p.elt i) := rfl

lemma enc_rel (c : P → unitInterval) (p : Path P) (i j : ℕ) :
    (enc c p).rel i j = decide (p.elt i < p.elt j) := rfl

/-- The path obtained by reordering its first `k` steps. -/
lemma exists_reorder (c : P → unitInterval) (p : Path P) {k : ℕ} {s : Equiv.Perm (Fin k)}
    (hs : IsLinExt k ((enc c p).res k) s) :
    ∃ q : Path P, (∀ i, q.elt i = p.elt (lift k s i)) ∧ (∀ n ≥ k, q.1 n = p.1 n) ∧
      enc c q = reorder (enc c p) k s hs := by
  let q := Path.ofSeq (fun i => p.elt (lift k s i)) (p.elt_inj.comp (lift k s).injective)
    (fun i j h => lift_natural (enc c p) hs i j (decide_eq_true h))
    (fun j y h => by
      obtain ⟨i, -, e⟩ := p.elt_down h.le
      exact ⟨(lift k s).symm i, by rw [Equiv.apply_symm_apply]; exact e⟩)
  have hq : ∀ i, q.elt i = p.elt (lift k s i) := Path.elt_ofSeq _ _ _ _
  have hlt : ∀ (t : Equiv.Perm (Fin k)) n, k ≤ n → ∀ i < n, lift k t i < n := fun t n hn i hi => by
    by_cases h : i < k
    · rw [show lift k t i = _ from lift_lt t ⟨i, h⟩]; exact (Fin.is_lt _).trans_le hn
    · rwa [lift_ge t (not_lt.1 h)]
  refine ⟨q, hq, fun n hn => ?_, ?_⟩
  · ext y
    rw [p.mem_iff, q.mem_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, hlt s n hn i hi, (hq i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨lift k s⁻¹ i, hlt _ n hn i hi, ?_⟩
      rw [hq, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  · apply Om.ext'
    · intro i; rw [enc_lab, hq]; rfl
    · intro i j; rw [enc_rel, hq, hq]; rfl

/-- If two paths have the same vertex of level `k`, then their first `k` steps differ by a reordering. -/
lemma exists_perm (c : P → unitInterval) (p q : Path P) {k : ℕ} (h : q.1 k = p.1 k) :
    ∃ s : Equiv.Perm (Fin k), IsLinExt k ((enc c p).res k) s ∧ ∀ a : Fin k, q.elt a = p.elt (s a) := by
  have h1 : ∀ a : Fin k, ∃ b : Fin k, p.elt b = q.elt a := fun a => by
    have : q.elt a ∈ p.1 k := by rw [← h, q.mem_iff]; exact ⟨a, a.2, rfl⟩
    obtain ⟨i, hi, e⟩ := (p.mem_iff _ _).1 this
    exact ⟨⟨i, hi⟩, e⟩
  choose f hf using h1
  have hinj : Function.Injective f := fun a b hab =>
    Fin.ext (q.elt_inj (by rw [← hf a, ← hf b, hab]))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun a b hab => ?_,
    fun a => (hf a).symm⟩
  have : p.elt (f a) < p.elt (f b) := of_decide_eq_true hab
  rw [hf, hf] at this
  exact Fin.lt_def.2 (q.elt_lt this)

/-! ### Topology of the space of paths -/

lemma Path.cont_vertex (n : ℕ) : @Continuous _ _ _ ⊥ fun p : Path P => p.1 n := by
  letI : TopologicalSpace (Finset P) := ⊥
  exact (continuous_apply n).comp continuous_induced_dom

lemma Path.cont_elt {Y : Type*} [TopologicalSpace Y] (F : P → Y) (i : ℕ) :
    Continuous fun p : Path P => F (p.elt i) := by
  letI : TopologicalSpace (Finset P) := ⊥
  haveI : DiscreteTopology (Finset P) := ⟨rfl⟩
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_)
  have h1 : ∀ n, ∀ᶠ q : Path P in 𝓝 p, q.1 n = p.1 n := fun n =>
    (Path.cont_vertex n).continuousAt.eventually_mem (isOpen_discrete {p.1 n}|>.mem_nhds rfl)
  have h2 : ∀ᶠ q : Path P in 𝓝 p, ∀ j ∈ Finset.range (i + 2), q.1 j = p.1 j :=
    (Finset.eventually_all _).2 fun j _ => h1 j
  filter_upwards [h2] with q hq
  rw [(Path.prefix_iff p q (i + 1)).1 (fun j hj => hq j (Finset.mem_range.2 (by omega))) i (by omega)]

lemma cont_enc (c : P → unitInterval) : Continuous (enc c) :=
  cont_mk (fun i => Path.cont_elt c i) fun i j => by
    letI : TopologicalSpace (Finset P) := ⊥
    haveI : DiscreteTopology (Finset P) := ⟨rfl⟩
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_)
    letI : TopologicalSpace P := ⊥
    haveI : DiscreteTopology P := ⟨rfl⟩
    have h1 : ∀ i, ∀ᶠ q : Path P in 𝓝 p, q.elt i = p.elt i := fun i =>
      (Path.cont_elt id i).continuousAt.eventually_mem (isOpen_discrete {p.elt i}|>.mem_nhds rfl)
    filter_upwards [h1 i, h1 j] with q h2 h3
    rw [enc_rel, enc_rel, h2, h3]

lemma enc_inj {c : P → unitInterval} (hc : Function.Injective c) : Function.Injective (enc c) :=
  fun p q h => Path.ext_elt fun i => hc (congrArg (fun ω : Om => ω.lab i) h)

end Path

/-! ### Central measures -/

section Central
variable {P : Type*} [PartialOrder P]

lemma LocallyFinitePoset.countable (hP : LocallyFinitePoset P) : Countable P := by
  have : (univ : Set P) ⊆ ⋃ n : ℕ, ⋃ D ∈ {D : Finset P | IsLowerSet (D : Set P) ∧ D.card = n},
      (D : Set P) := by
    intro x _
    refine mem_iUnion.2 ⟨(hP.finite_Iic x).toFinset.card, mem_iUnion₂.2 ⟨(hP.finite_Iic x).toFinset, ⟨?_, rfl⟩, ?_⟩⟩
    · rw [Finite.coe_toFinset]; exact IsLowerSet.Iic x
    · simp
  refine countable_univ_iff.1 (Countable.mono this ?_)
  exact countable_iUnion fun n => (hP.finite_level n).countable.biUnion fun D _ => D.countable_toSet

omit [PartialOrder P] in
lemma exists_label [Countable P] : ∃ c : P → unitInterval, Function.Injective c := by
  obtain ⟨f, hf⟩ := exists_injective_nat P
  refine ⟨fun x => ⟨1 / ((f x : ℝ) + 1), by positivity, ?_⟩, fun x y h => hf ?_⟩
  · rw [div_le_one (by positivity)]; linarith [(f x).cast_nonneg (α := ℝ)]
  · have h := congrArg Subtype.val h
    simp only [one_div, inv_inj, add_left_inj, Nat.cast_inj] at h
    exact h

lemma compactSpace_path (hP : LocallyFinitePoset P) : CompactSpace (Path P) := by
  letI : TopologicalSpace (Finset P) := ⊥
  haveI : DiscreteTopology (Finset P) := ⟨rfl⟩
  have he : IsEmbedding (Subtype.val : Path P → ℕ → Finset P) := ⟨⟨rfl⟩, Subtype.val_injective⟩
  have himg : (Subtype.val '' (univ : Set (Path P)) : Set (ℕ → Finset P)) = range Subtype.val :=
    image_univ
  refine isCompact_univ_iff.1 (he.isCompact_iff.2 ?_)
  refine himg ▸ ?_
  have hK : IsCompact (univ.pi fun n : ℕ => {D : Finset P | IsLowerSet (D : Set P) ∧ D.card = n}) :=
    isCompact_univ_pi fun n => (hP.finite_level n).isCompact
  refine hK.of_isClosed_subset ?_ ?_
  · have : range (Subtype.val : Path P → ℕ → Finset P) =
        ⋂ n, (fun p : ℕ → Finset P => (p n, p (n + 1))) ⁻¹'
          {D | IsLowerSet (D.1 : Set P) ∧ D.1.card = n ∧ D.1 ⊆ D.2} := by
      ext p
      simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
      exact ⟨fun ⟨q, h⟩ => h ▸ q.2, fun h => ⟨⟨p, h⟩, rfl⟩⟩
    rw [this]
    exact isClosed_iInter fun n => (isClosed_discrete _).preimage
      ((continuous_apply n).prodMk (continuous_apply (n + 1)))
  · rintro _ ⟨p, rfl⟩ n _
    exact ⟨(p.2 n).1, (p.2 n).2.1⟩

lemma enc_emb (hP : LocallyFinitePoset P) {c : P → unitInterval} (hc : Function.Injective c) :
    IsClosedEmbedding (enc c) := by
  haveI := compactSpace_path hP
  exact (cont_enc c).isClosedEmbedding (enc_inj hc)

/-- The preimage of a basic event with prescribed labels is a cylinder. -/
lemma cyl_eq {c : P → unitInterval} (hc : Function.Injective c) (p : Path P) (n : ℕ) :
    cyl p n = enc c ⁻¹' basicEvent n (fun a => {c (p.elt a)}) ((enc c p).res n) := by
  ext q
  rw [cyl, mem_ofPred_eq, Path.prefix_iff]
  constructor
  · intro h
    refine ⟨fun a => congrArg c (h a a.2), ?_⟩
    funext a b
    change decide _ = decide _
    rw [h a a.2, h b b.2]
  · rintro ⟨h, -⟩ i hi
    exact hc (h ⟨i, hi⟩)

/-- A measure on paths is central iff its image in `Ω` is order-invariant. -/
theorem central_iff [Countable P] {c : P → unitInterval} (hc : Function.Injective c)
    (he : IsClosedEmbedding (enc c)) (μ : Measure (Path P)) :
    Central μ ↔ OrderInvariant (μ.map (enc c)) := by
  have hm : Measurable (enc c) := (cont_enc c).measurable
  have hmb : ∀ {k : ℕ} {B : Fin k → Set unitInterval} (_ : ∀ a, MeasurableSet (B a)) r,
      MeasurableSet (basicEvent k B r) := fun {k B} hB r => by
    have : basicEvent k B r = (⋂ a : Fin k, (fun ω : Om => ω.lab a) ⁻¹' B a) ∩ {ω | ω.res k = r} := by
      ext ω; simp [basicEvent]
    rw [this]
    exact (MeasurableSet.iInter fun a => (cont_lab _).measurable (hB _)).inter (meas_res k _)
  constructor
  · intro hμ k B r s hB hr hs
    rw [Measure.map_apply hm (hmb hB r), Measure.map_apply hm (hmb (fun a => hB (s a)) _)]
    -- words of length `k`
    let W : Path P → Fin k → P := fun p a => p.elt a
    let pat : (Fin k → P) → Fin k → Fin k → Bool := fun w a b => decide (w a < w b)
    let T : (Fin k → Set unitInterval) → (Fin k → Fin k → Bool) → Set (Fin k → P) := fun B r =>
      {w | (∀ a, c (w a) ∈ B a) ∧ pat w = r}
    have hT : ∀ B r, enc c ⁻¹' basicEvent k B r = W ⁻¹' T B r := fun B r => rfl
    have hW : ∀ w, MeasurableSet (W ⁻¹' {w}) := fun w => by
      have : W ⁻¹' {w} = ⋂ a : Fin k, (fun p : Path P => c (p.elt a)) ⁻¹' {c (w a)} := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_iInter, W, funext_iff, hc.eq_iff]
      rw [this]
      exact MeasurableSet.iInter fun a => (Path.cont_elt c a).measurable (measurableSet_singleton _)
    have hne : ∀ (r : Fin k → Fin k → Bool) (s : Equiv.Perm (Fin k)), IsLinExt k r s →
        ∀ w, pat w = r → ∀ p, W p = w → ∃ q : Path P, W q = w ∘ s ∧ q.1 k = p.1 k := by
      intro r s hs w hw p hp
      have hs' : IsLinExt k ((enc c p).res k) s := by
        have : (enc c p).res k = r := by rw [← hw, ← hp]; rfl
        rw [this]; exact hs
      obtain ⟨q, h1, h2, -⟩ := exists_reorder c p hs'
      refine ⟨q, ?_, h2 k le_rfl⟩
      funext a
      change q.elt a = _
      rw [h1, lift_lt, ← hp]; rfl
    have hcyl : ∀ p, W ⁻¹' {W p} = cyl p k := fun p => by
      ext q
      refine Iff.trans ?_ (Path.prefix_iff p q k).symm
      exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun a => h a a.2⟩
    have hsing : ∀ w, pat w = r → μ (W ⁻¹' {w}) = μ (W ⁻¹' {w ∘ s}) := by
      intro w hw
      by_cases h : ∃ p, W p = w
      · obtain ⟨p, hp⟩ := h
        obtain ⟨q, hq, hk⟩ := hne r s hs w hw p hp
        rw [← hq, ← hp, hcyl, hcyl]
        exact hμ k p q hk.symm
      · have h' : ¬ ∃ q, W q = w ∘ s := by
          rintro ⟨q, hq⟩
          obtain ⟨p, hp, -⟩ := hne (rs' r s) s⁻¹ (mem_linExts.1 (inv_mem hr s)) (w ∘ s)
            (by rw [← hw]; rfl) q hq
          exact h ⟨p, by rw [hp]; funext a; simp⟩
        have e1 : W ⁻¹' {w} = ∅ := eq_empty_of_forall_notMem fun p hp => h ⟨p, hp⟩
        have e2 : W ⁻¹' {w ∘ s} = ∅ := eq_empty_of_forall_notMem fun p hp => h' ⟨p, hp⟩
        rw [e1, e2]
    rw [hT, hT, ← tsum_measure_preimage_singleton (to_countable _) fun w _ => hW w,
      ← tsum_measure_preimage_singleton (to_countable _) fun w _ => hW w]
    let e : T B r ≃ T (fun a => B (s a)) (fun a b => r (s a) (s b)) :=
      { toFun := fun w => ⟨w.1 ∘ s, fun a => w.2.1 (s a), by
          funext a b; exact congrFun (congrFun w.2.2 (s a)) (s b)⟩
        invFun := fun w => ⟨w.1 ∘ s.symm, fun a => by simpa using w.2.1 (s.symm a), by
          funext a b
          have := congrFun (congrFun w.2.2 (s.symm a)) (s.symm b)
          simpa [pat] using this⟩
        left_inv := fun w => Subtype.ext (by funext a; simp)
        right_inv := fun w => Subtype.ext (by funext a; simp) }
    rw [← e.tsum_eq]
    exact tsum_congr fun w => hsing w.1 w.2.2
  · intro hμ n p q h
    obtain ⟨s, hs, hq⟩ := exists_perm c p q h.symm
    have hB : ∀ a : Fin n, MeasurableSet ({c (p.elt a)} : Set unitInterval) := fun _ =>
      measurableSet_singleton _
    have := hμ n _ _ s hB (res_sub (enc c p) n) hs
    rw [Measure.map_apply hm (hmb hB _), Measure.map_apply hm (hmb (fun a => hB (s a)) _)] at this
    rw [cyl_eq hc, cyl_eq hc, this]
    have e1 : (fun a : Fin n => ({c (q.elt a)} : Set unitInterval)) = fun a => {c (p.elt (s a))} := by
      funext a; rw [hq]
    have e2 : (enc c q).res n = fun a b => (enc c p).res n (s a) (s b) := by
      funext a b
      change decide _ = decide _
      rw [hq, hq]
    rw [e1, e2]

/-! ### Corollary 1.5 -/

lemma pushforward_inj {c : P → unitInterval} (he : IsClosedEmbedding (enc c)) :
    Function.Injective fun μ : ProbabilityMeasure (Path P) => μ.map (enc c) := fun μ₁ μ₂ h =>
  Subtype.ext (he.measurableEmbedding.map_injective (congrArg
    (fun ρ : ProbabilityMeasure Om => (ρ : Measure Om)) h))

theorem ergodic_iff [Countable P] {c : P → unitInterval} (hc : Function.Injective c)
    (he : IsClosedEmbedding (enc c)) (μ : ProbabilityMeasure (Path P)) :
    ErgodicCentral μ ↔ ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) (μ.map (enc c)) := by
  have hme := he.measurableEmbedding
  have hm := hme.measurable
  have hmap : ∀ (a b : NNReal) (μ₁ μ₂ : Measure (Path P)),
      (a • μ₁ + b • μ₂).map (enc c) = a • μ₁.map (enc c) + b • μ₂.map (enc c) := fun a b _ _ => by
    rw [Measure.map_add _ _ hm, Measure.map_smul a hm.aemeasurable,
      Measure.map_smul b hm.aemeasurable]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(central_iff hc he _).1 h1, fun ρ₁ ρ₂ o1 o2 a b ha hb hab e => ?_⟩
    have hnull : (μ.map (enc c) : Measure Om) (range (enc c))ᶜ = 0 := by
      change (μ : Measure (Path P)).map (enc c) _ = 0
      rw [Measure.map_apply hm hme.measurableSet_range.compl]; simp
    rw [e, add_apply, add_eq_zero] at hnull
    have pull : ∀ (ρ : ProbabilityMeasure Om) (a : NNReal), 0 < a →
        (a • (ρ : Measure Om)) (range (enc c))ᶜ = 0 →
        ∃ κ : ProbabilityMeasure (Path P), κ.map (enc c) = ρ := by
      intro ρ a ha h
      have h0 : (ρ : Measure Om) (range (enc c))ᶜ = 0 := by
        rw [smul_apply] at h
        rcases smul_eq_zero.1 h with h | h
        · exact absurd h ha.ne'
        · exact h
      have e1 : ((ρ : Measure Om).comap (enc c)).map (enc c) = ρ := by
        rw [hme.map_comap]; exact Measure.restrict_eq_self_of_ae_mem h0
      have ip : IsProbabilityMeasure ((ρ : Measure Om).comap (enc c)) := by
        rw [← Measure.isProbabilityMeasure_map_iff hm.aemeasurable, e1]; infer_instance
      exact ⟨⟨_, ip⟩, Subtype.ext e1⟩
    obtain ⟨κ₁, rfl⟩ := pull ρ₁ a ha hnull.1
    obtain ⟨κ₂, rfl⟩ := pull ρ₂ b hb hnull.2
    have := h2 κ₁ κ₂ ((central_iff hc he _).2 o1) ((central_iff hc he _).2 o2) a b ha hb hab
      (hme.map_injective (e.trans (hmap a b _ _).symm))
    rw [this.1, this.2]; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(central_iff hc he _).2 h1, fun μ₁ μ₂ o1 o2 a b ha hb hab e => ?_⟩
    have := h2 (μ₁.map (enc c)) (μ₂.map (enc c)) ((central_iff hc he _).1 o1)
      ((central_iff hc he _).1 o2) a b ha hb hab (by
        change (μ : Measure (Path P)).map (enc c) = _
        rw [e]; exact hmap a b _ _)
    exact ⟨pushforward_inj he this.1, pushforward_inj he this.2⟩

/-- **Vershik's Conjecture 1** (arXiv:1304.2193), for the graph of the finite down-sets of any poset
`P` as above: the ergodic central measures form a weakly closed set. -/
theorem vershik_conjecture1 (hP : LocallyFinitePoset P) :
    IsClosed {μ : ProbabilityMeasure (Path P) | ErgodicCentral μ} := by
  haveI := hP.countable
  obtain ⟨c, hc⟩ := exists_label (P := P)
  have he := enc_emb hP hc
  have : {μ : ProbabilityMeasure (Path P) | ErgodicCentral μ} = (fun μ => μ.map (enc c)) ⁻¹'
      {μ : ProbabilityMeasure Om | ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ} := by
    ext μ; exact ergodic_iff hc he μ
  rw [this]
  exact isClosed_extremal.preimage (ProbabilityMeasure.continuous_map (cont_enc c))

lemma tails_elt {p q : Path P} {N : ℕ} (h : q ∈ tails p N) {n : ℕ} (hn : N ≤ n) :
    q.elt n = p.elt n := by
  have h1 : q.elt n ∈ p.1 (n + 1) := by
    rw [← h (n + 1) (by omega), q.mem_succ]; exact Or.inr rfl
  rcases (p.mem_succ _ _).1 h1 with h2 | h2
  · rw [← h n hn] at h2; exact absurd h2 (q.elt_notMem n)
  · exact h2

/-- The reorderings of the first `N` steps of `p` are exactly the paths in `tails p N`. -/
lemma tails_perm (c : P → unitInterval) {p q : Path P} {N : ℕ} (h : q ∈ tails p N) :
    ∃ (s : Equiv.Perm (Fin N)) (_ : IsLinExt N ((enc c p).res N) s), ∀ i, q.elt i = p.elt (lift N s i) := by
  obtain ⟨s, hs, hq⟩ := exists_perm c p q (h N le_rfl)
  refine ⟨s, hs, fun i => ?_⟩
  by_cases hi : i < N
  · rw [show lift N s i = _ from lift_lt s ⟨i, hi⟩]; exact hq ⟨i, hi⟩
  · rw [lift_ge s (not_lt.1 hi)]; exact tails_elt h (not_lt.1 hi)

lemma pathMeasure_map (c : P → unitInterval) (p : Path P) (N : ℕ) :
    (pathMeasure p N).map (enc c) = nuMeasure N (enc c p) := by
  have hm : Measurable (enc c) := (cont_enc c).measurable
  set L := linExts N ((enc c p).res N)
  choose φ h1 h2 h3 using fun s : L => exists_reorder c p (mem_linExts.1 s.2)
  have hinj : ∀ s t : L, φ s = φ t → s = t := fun s t h => by
    refine Subtype.ext (Equiv.ext fun a => Fin.ext ?_)
    have := h1 s a
    rw [h, h1 t a] at this
    have := p.elt_inj this
    rw [lift_lt, lift_lt] at this
    exact this.symm
  have himg : (tails_finite p N).toFinset = L.attach.image φ := by
    ext q
    simp only [Finite.mem_toFinset, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · intro hq
      obtain ⟨s, hs, e⟩ := tails_perm c hq
      exact ⟨⟨s, mem_linExts.2 hs⟩, Path.ext_elt fun i => (h1 _ i).trans (e i).symm⟩
    · rintro ⟨s, rfl⟩; exact h2 s
  have hcard : (tails_finite p N).toFinset.card = L.card := by
    rw [himg, Finset.card_image_of_injective _ (fun s t => hinj s t), Finset.card_attach]
  unfold pathMeasure nuMeasure
  rw [Measure.map_smul _ hm.aemeasurable, hcard, himg,
    Finset.sum_image fun s _ t _ h => hinj s t h]
  congr 1
  ext t ht
  rw [Measure.map_apply hm ht]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.dirac_apply' _ (hm ht), Measure.dirac_apply' _ ht, ← h3 s]; rfl

/-- **Corollary 1.5, characterization.** The ergodic central measures are exactly the weak limits
of uniform random paths from `∅` to vertices of `Γ(P)` whose levels tend to infinity. -/
theorem ergodic_iff_limit (hP : LocallyFinitePoset P) (μ : ProbabilityMeasure (Path P)) :
    ErgodicCentral μ ↔ ∃ (ν : ℕ → ℕ) (p : ℕ → Path P), Tendsto ν atTop atTop ∧
      Tendsto (fun i => pathLaw (p i) (ν i)) atTop (𝓝 μ) := by
  have := hP.countable
  have := compactSpace_path hP
  obtain ⟨c, hc⟩ := exists_label (P := P)
  have he := enc_emb hP hc
  have : SecondCountableTopology (Path P) := he.isEmbedding.secondCountableTopology
  have : T2Space (Path P) := he.isEmbedding.t2Space
  have : TopologicalSpace.MetrizableSpace (Path P) := he.isEmbedding.metrizableSpace
  have hF : IsClosedEmbedding fun μ : ProbabilityMeasure (Path P) => μ.map (enc c) :=
    (ProbabilityMeasure.continuous_map (cont_enc c)).isClosedEmbedding (pushforward_inj he)
  have key : ∀ (ν : ℕ → ℕ) (p : ℕ → Path P), Tendsto (fun i => pathLaw (p i) (ν i)) atTop (𝓝 μ) ↔
      Tendsto (fun i => nu (ν i) (enc c (p i))) atTop (𝓝 (μ.map (enc c))) := fun ν p => by
    rw [hF.isEmbedding.tendsto_nhds_iff]
    have : (fun i => nu (ν i) (enc c (p i))) =
        (fun μ : ProbabilityMeasure (Path P) => μ.map (enc c)) ∘ fun i => pathLaw (p i) (ν i) := by
      funext i; exact Subtype.ext (pathMeasure_map c (p i) (ν i)).symm
    rw [this]
  rw [ergodic_iff hc he]
  constructor
  · intro h
    have hS : ∀ᵐ ω ∂(μ.map (enc c) : Measure Om), ω ∈ range (enc c) :=
      (ae_map_iff (cont_enc c).measurable.aemeasurable he.measurableEmbedding.measurableSet_range).2
        (Eventually.of_forall fun p => mem_range_self p)
    obtain ⟨ν, w, h1, h2, h3, -⟩ := extremal_limit h hS
    choose p hp using h2
    refine ⟨ν, p, h1, (key ν p).2 ?_⟩
    simpa only [hp] using h3
  · rintro ⟨ν, p, h1, h2⟩
    exact limit_extremal h1 ((key ν p).1 h2)

end Central

end BL
