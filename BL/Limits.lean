module

public import BL.Swap

/-!
# Limits of finite posets

Theorem 1.2: weak limits of uniform linear extensions of finite labeled posets, with sizes tending
to infinity, are order-invariant and extremal. Corollary 1.4: when repeated labels are allowed, the
extremal order-invariant measures are exactly these limits, and they form a closed set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL

open CP CP.Stanley Classical

/-! ### The laws `ν^n(ω)` and the exchanges -/

lemma lift_fsg {n i : ℕ} (hi : i + 1 < n) (a : ℕ) : lift n (fsg i hi) a = sg i a := by
  by_cases h : a < n
  · exact (lift_lt (fsg i hi) ⟨a, h⟩).trans (fsg_val hi _)
  · rw [lift_ge _ (not_lt.1 h), sg_apply]
    split_ifs <;> omega

lemma reorder_congr {ω : Om} {n : ℕ} {s t : Equiv.Perm (Fin n)} (h : s = t) (hs) (ht) :
    reorder ω n s hs = reorder ω n t ht := by subst h; rfl

lemma fsg_sq {k i : ℕ} (hi : i + 1 < k) : fsg (k := k) i hi * fsg i hi = 1 := by
  ext a; simp [fsg]

lemma fsg_mul_mul {k i : ℕ} (hi : i + 1 < k) (s : Equiv.Perm (Fin k)) :
    fsg i hi * (fsg i hi * s) = s := by rw [← mul_assoc, fsg_sq, one_mul]

/-- Exchanging after reordering. -/
lemma sw_reorder {ω : Om} {n i : ℕ} (hi : i + 1 < n) {s : Equiv.Perm (Fin n)}
    (hs : IsLinExt n (ω.res n) s) :
    ∃ t, ∃ ht : IsLinExt n (ω.res n) t, sw i (reorder ω n s hs) = reorder ω n t ht ∧
      t = if ω.res n (s ⟨i, by omega⟩) (s ⟨i + 1, hi⟩) = true then s else s * fsg i hi := by
  have e : (reorder ω n s hs).rel i (i + 1) = ω.res n (s ⟨i, by omega⟩) (s ⟨i + 1, hi⟩) := by
    change ω.rel (lift n s i) (lift n s (i + 1)) = ω.rel _ _
    rw [show lift n s i = _ from lift_lt s ⟨i, by omega⟩,
      show lift n s (i + 1) = _ from lift_lt s ⟨i + 1, hi⟩]
  by_cases h : ω.res n (s ⟨i, by omega⟩) (s ⟨i + 1, hi⟩) = true
  · exact ⟨s, hs, sw_pos (e.trans h), by rw [ite_eq_left h]⟩
  · have h' : ¬ (reorder ω n s hs).rel i (i + 1) = true := by rwa [e]
    have key : ∀ a, lift n (s * fsg i hi) a = lift n s (sg i a) := fun a => by
      rw [map_mul, Equiv.Perm.mul_apply, lift_fsg]
    have ht : IsLinExt n (ω.res n) (s * fsg i hi) := by
      intro a b hab
      have := (sw i (reorder ω n s hs)).2.1 a b
      refine this ?_
      change (sw i (reorder ω n s hs)).rel a b = true
      rw [sw_rel h']
      change ω.rel (lift n s (sg i a)) (lift n s (sg i b)) = true
      rw [← key, ← key, lift_lt, lift_lt]
      exact hab
    refine ⟨s * fsg i hi, ht, ?_, by rw [ite_eq_right h]⟩
    apply Om.ext'
    · intro a
      rw [sw_lab h']
      change ω.lab _ = ω.lab _
      rw [key]
    · intro a b
      rw [sw_rel h']
      change ω.rel _ _ = ω.rel _ _
      rw [key, key]

/-- The set of the reorderings of the first `n` elements, with multiplicity. -/
lemma nu_integral (n : ℕ) (ω : Om) {g : Om → ℝ} (hg : Continuous g) :
    ∫ ω', g ω' ∂(nu n ω : Measure Om) = (∑ s ∈ (linExts n (ω.res n)).attach,
      g (reorder ω n s.1 (mem_linExts.1 s.2))) / (linExts n (ω.res n)).card :=
  integral_nu n ω g hg.stronglyMeasurable

lemma pm_ext {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ₁ μ₂ : ProbabilityMeasure X}
    (h : ∀ f : BoundedContinuousFunction X ℝ,
      ∫ x, f x ∂(μ₁ : Measure X) = ∫ x, f x ∂(μ₂ : Measure X)) : μ₁ = μ₂ := by
  have i1 : IsFiniteMeasure (μ₁ : Measure X) := inferInstance
  have i2 : IsFiniteMeasure (μ₂ : Measure X) := inferInstance
  exact Subtype.ext (@ext_of_forall_integral_eq_of_IsFiniteMeasure _ _ _ _ _ _ _ i1 i2 h)

/-- `ν^n(ω)` is invariant under the exchanges of the first `n` elements. -/
theorem nu_sw (ω : Om) {n i : ℕ} (hi : i + 1 < n) :
    (nu n ω : Measure Om).map (sw i) = (nu n ω : Measure Om) := by
  have ip : IsProbabilityMeasure ((nu n ω : Measure Om).map (sw i)) :=
    (Measure.isProbabilityMeasure_map_iff (cont_sw i).measurable.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map (cont_sw i).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    nu_integral n ω (g := fun x => f (sw i x)) (f.continuous.comp (cont_sw i)), nu_integral n ω f.continuous]
  congr 1
  let L := linExts n (ω.res n)
  let φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun s =>
    if ω.res n (s ⟨i, by omega⟩) (s ⟨i + 1, hi⟩) = true then s else s * fsg i hi
  have hφ : ∀ s : L, φ s ∈ L := fun s => by
    obtain ⟨t, ht, -, h⟩ := sw_reorder hi (mem_linExts.1 s.2)
    rw [show φ s = t from h.symm]; exact mem_linExts.2 ht
  have hφφ : ∀ s ∈ L, φ (φ s) = s := by
    intro s hs
    by_cases h : ω.res n (s ⟨i, by omega⟩) (s ⟨i + 1, hi⟩) = true
    · simp only [φ, ite_eq_left h]
    · have h2 : ¬ ω.res n ((s * fsg i hi) ⟨i, by omega⟩) ((s * fsg i hi) ⟨i + 1, hi⟩) = true := by
        simp only [Equiv.Perm.mul_apply, fsg, Equiv.swap_apply_left, Equiv.swap_apply_right]
        intro hc
        have := Fin.lt_def.1 (mem_linExts.1 hs _ _ hc)
        simp at this
      simp only [φ, ite_eq_right h, ite_eq_right h2]
      rw [mul_assoc, fsg_sq, mul_one]
  refine Finset.sum_bij' (fun s _ => ⟨φ s, hφ s⟩) (fun s _ => ⟨φ s, hφ s⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_attach _ _)
    (fun s _ => Subtype.ext (hφφ s s.2)) (fun s _ => Subtype.ext (hφφ s s.2)) fun s _ => ?_
  obtain ⟨t, ht, e, h⟩ := sw_reorder hi (mem_linExts.1 s.2)
  rw [e]
  exact congrArg f (reorder_congr h _ _)

/-- `ν^n(s_i ω) = ν^n(ω)` for the exchanges of the first `n` elements. -/
theorem nu_of_sw (ω : Om) {n i : ℕ} (hi : i + 1 < n) : nu n (sw i ω) = nu n ω := by
  by_cases h : ω.rel i (i + 1) = true
  · rw [sw_pos h]
  refine pm_ext fun f => ?_
  rw [nu_integral n _ f.continuous, nu_integral n ω f.continuous]
  have hr : ∀ a b, (sw i ω).res n a b = ω.res n (fsg i hi a) (fsg i hi b) := fun a b => by
    change (sw i ω).rel a b = ω.rel _ _
    rw [sw_rel h, fsg_val, fsg_val]
  have h1 : ∀ s, s ∈ linExts n ((sw i ω).res n) ↔ fsg i hi * s ∈ linExts n (ω.res n) := fun s => by
    rw [mem_linExts, mem_linExts]
    simp only [IsLinExt, hr, Equiv.Perm.mul_apply]
  have h2 : ∀ s, s ∈ linExts n (ω.res n) → fsg i hi * s ∈ linExts n ((sw i ω).res n) := fun s hs => by
    rw [h1, ← mul_assoc, fsg_sq, one_mul]; exact hs
  have hc : (linExts n ((sw i ω).res n)).card = (linExts n (ω.res n)).card :=
    Finset.card_bij' (fun s _ => fsg i hi * s) (fun s _ => fsg i hi * s)
      (fun s hs => (h1 s).1 hs) h2 (fun s _ => by rw [← mul_assoc, fsg_sq, one_mul])
      fun s _ => by rw [← mul_assoc, fsg_sq, one_mul]
  rw [hc]
  congr 1
  refine Finset.sum_bij' (fun s _ => ⟨fsg i hi * s, (h1 s).1 s.2⟩) (fun s _ => ⟨fsg i hi * s, h2 s s.2⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_attach _ _)
    (fun s _ => Subtype.ext (fsg_mul_mul hi _))
    (fun s _ => Subtype.ext (fsg_mul_mul hi _)) fun s _ => ?_
  congr 1
  apply Om.ext'
  · intro a
    change (sw i ω).lab _ = ω.lab _
    rw [sw_lab h, map_mul, Equiv.Perm.mul_apply, lift_fsg]
  · intro a b
    change (sw i ω).rel _ _ = ω.rel _ _
    rw [sw_rel h, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, lift_fsg, lift_fsg]

/-! ### Theorem 1.2 for records of finite posets -/

/-- A limit of measures `μ_i`, where `μ_i` is invariant under the first `n_i` exchanges and
`n_i → ∞`, is invariant under all exchanges. -/
theorem swapInv_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {ν : ι → ℕ}
    {κ : ι → ProbabilityMeasure Om} {μ : ProbabilityMeasure Om} (hν : Tendsto ν l atTop)
    (hκ : ∀ j i, i + 1 < ν j → (κ j : Measure Om).map (sw i) = κ j) (h : Tendsto κ l (𝓝 μ)) :
    SwapInv (μ : Measure Om) := by
  intro i
  have h1 := ((ProbabilityMeasure.continuous_map (cont_sw i)).tendsto μ).comp h
  have h2 : Tendsto κ l (𝓝 (μ.map (sw i))) := by
    refine h1.congr' ?_
    filter_upwards [hν.eventually_ge_atTop (i + 2)] with j hj
    exact Subtype.ext (hκ j i (by omega))
  exact congrArg (fun ρ : ProbabilityMeasure Om => (ρ : Measure Om)) (tendsto_nhds_unique h2 h)

/-- Limits of the laws `ν^{n_i}(ω_i)` with `n_i → ∞` are order-invariant and extremal. -/
theorem limit_extremal {μ : ProbabilityMeasure Om} {ν : ℕ → ℕ} {w : ℕ → Om}
    (hν : Tendsto ν atTop atTop) (hω : Tendsto (fun i => nu (ν i) (w i)) atTop (𝓝 μ)) :
    ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ :=
  extremal_of_limit (orderInvariant_of_swapInv
    (swapInv_of_tendsto hν (fun j _ hi => nu_sw (w j) hi) hω)) hν hω

/-! ### Finite labeled posets -/

section Poset
variable {Q : Type*} [Fintype Q] [PartialOrder Q]

lemma LE_nonempty : (linearExtensions : Finset (Q ≃ Fin (Fintype.card Q))).Nonempty := by
  let _ : Fintype (LinearExtension Q) := ‹Fintype Q›
  let e : Fin (Fintype.card Q) ≃o LinearExtension Q := Fintype.orderIsoFinOfCardEq _ rfl
  let ι : Q ≃ LinearExtension Q := Equiv.refl Q
  refine ⟨ι.trans e.symm.toEquiv, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y hxy => ?_⟩⟩
  refine e.symm.strictMono (lt_of_le_of_ne ((toLinearExtension (α := Q)).monotone hxy.le) fun h => ?_)
  exact hxy.ne h

/-- `ν^Q` is a law `ν^{|Q|}(ω)`. -/
lemma posetMeasure_eq (c : Q → unitInterval) (σ₀ : Q ≃ Fin (Fintype.card Q)) (h₀ : σ₀ ∈ (linearExtensions : Finset (Q ≃ Fin (Fintype.card Q)))) :
    posetMeasure c = nuMeasure (Fintype.card Q) (record c σ₀ h₀) := by
  let N := Fintype.card Q
  let ω := record c σ₀ h₀
  have hres : ∀ a b : Fin N, ω.res N a b = decide (σ₀.symm a < σ₀.symm b) := fun a b => by
    change (if h : (a : ℕ) < N ∧ (b : ℕ) < N then _ else _) = _
    rw [dite_eq_left ⟨a.2, b.2⟩]
  have hmem : ∀ s : Equiv.Perm (Fin N), s ∈ linExts N (ω.res N) ↔
      σ₀.trans s.symm ∈ (linearExtensions : Finset (Q ≃ Fin N)) := by
    intro s
    rw [mem_linExts]
    simp only [linearExtensions, Finset.mem_filter, Finset.mem_univ, true_and, IsLinExt, hres,
      decide_eq_true_eq, Equiv.trans_apply]
    constructor
    · intro h x y hxy
      exact h _ _ (by simpa using hxy)
    · intro h a b hab
      simpa using h _ _ hab
  have hc : (linExts N (ω.res N)).card = (linearExtensions : Finset (Q ≃ Fin N)).card := by
    refine Finset.card_bij' (fun s _ => σ₀.trans s.symm) (fun σ _ => (σ₀.symm.trans σ).symm)
      (fun s hs => (hmem s).1 hs) (fun σ hσ => (hmem _).2 ?_) (fun s _ => ?_) fun σ _ => ?_
    · convert hσ using 1; ext x; simp
    · ext a; simp
    · ext x; simp
  unfold posetMeasure nuMeasure
  rw [hc]
  congr 1
  symm
  refine Finset.sum_bij' (fun s _ => ⟨σ₀.trans s.1.symm, (hmem s).1 s.2⟩)
    (fun σ _ => ⟨(σ₀.symm.trans σ.1).symm, (hmem _).2 (by
      convert σ.2 using 1; ext x; simp)⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => Finset.mem_attach _ _)
    (fun s _ => Subtype.ext (by ext a; simp)) (fun σ _ => Subtype.ext (by ext a; simp)) fun s _ => ?_
  congr 1
  have hl : ∀ a (ha : a < N), lift N s.1 a = s.1 ⟨a, ha⟩ := fun a ha => lift_lt s.1 ⟨a, ha⟩
  apply Om.ext'
  · intro a
    change (if h : lift N s.1 a < N then c (σ₀.symm ⟨_, h⟩) else 0) =
      if h : a < N then c ((σ₀.trans s.1.symm).symm ⟨a, h⟩) else 0
    by_cases ha : a < N
    · have h1 : lift N s.1 a < N := by rw [hl a ha]; exact Fin.is_lt _
      rw [dite_eq_left h1, dite_eq_left ha]
      have : (⟨lift N s.1 a, h1⟩ : Fin N) = s.1 ⟨a, ha⟩ := Fin.ext (hl a ha)
      rw [this]; rfl
    · have h1 : ¬ lift N s.1 a < N := by rwa [lift_ge s.1 (not_lt.1 ha)]
      rw [dite_eq_right h1, dite_eq_right ha]
  · intro a b
    change (if h : lift N s.1 a < N ∧ lift N s.1 b < N then
        decide (σ₀.symm ⟨_, h.1⟩ < σ₀.symm ⟨_, h.2⟩) else false) =
      if h : a < N ∧ b < N then decide ((σ₀.trans s.1.symm).symm ⟨a, h.1⟩ <
        (σ₀.trans s.1.symm).symm ⟨b, h.2⟩) else false
    have hlt : ∀ a, lift N s.1 a < N ↔ a < N := fun a => by
      by_cases ha : a < N
      · rw [hl a ha]; exact ⟨fun _ => ha, fun _ => Fin.is_lt _⟩
      · rw [lift_ge s.1 (not_lt.1 ha)]
    by_cases ha : a < N ∧ b < N
    · have h1 : lift N s.1 a < N ∧ lift N s.1 b < N := ⟨(hlt a).2 ha.1, (hlt b).2 ha.2⟩
      rw [dite_eq_left h1, dite_eq_left ha]
      have e1 : (⟨lift N s.1 a, h1.1⟩ : Fin N) = s.1 ⟨a, ha.1⟩ := Fin.ext (hl a ha.1)
      have e2 : (⟨lift N s.1 b, h1.2⟩ : Fin N) = s.1 ⟨b, ha.2⟩ := Fin.ext (hl b ha.2)
      rw [e1, e2]; rfl
    · rw [dite_eq_right ha, dite_eq_right (by rwa [hlt, hlt])]

end Poset

/-- **Theorem 1.2.** Let `Q_n` be finite posets with labels in `[0,1]` and `|Q_n| → ∞`. If the laws
of uniform linear extensions of the `Q_n` converge weakly to `μ`, then `μ` is order-invariant and
extremal. -/
theorem limits_extremal (Q : ℕ → Type) [∀ n, Fintype (Q n)] [∀ n, PartialOrder (Q n)]
    (c : ∀ n, Q n → unitInterval) (hQ : Tendsto (fun n => Fintype.card (Q n)) atTop atTop)
    (μ : ProbabilityMeasure Om) (h : Tendsto (fun n => posetLaw (c n)) atTop (𝓝 μ)) :
    ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ := by
  choose σ hσ using fun n => LE_nonempty (Q := Q n)
  refine limit_extremal hQ (w := fun n => record (c n) (σ n) (hσ n)) ?_
  have : (fun n => posetLaw (c n)) = fun n => nu (Fintype.card (Q n)) (record (c n) (σ n) (hσ n)) := by
    funext n; exact Subtype.ext (posetMeasure_eq (c n) (σ n) (hσ n))
  rwa [← this]

end BL
