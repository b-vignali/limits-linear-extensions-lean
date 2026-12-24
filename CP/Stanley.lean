module

public import BL.Defs

/-!
# Stanley's volume formula for order polytopes

For a finite poset `β` with `|β| = m`, `e(β) = m! · vol O(β)`, where `e(β)` is the number of
linear extensions `g : β ≃ Fin m` (`i < j → g i < g j`) and
`O(β) = {f ∈ [0,1]^β | i ≤ j → f i ≤ f j}`.

Proof: the cube minus the null set of ties is the disjoint union of the `m!` simplices
`Δ σ = {f | σ i < σ j → f i < f j}`, all of the same volume (coordinate permutations preserve
volume), so each has volume `1/m!`; and `O(β)` minus ties is the union of the `Δ σ` over the
linear extensions `σ`.
-/

@[expose] public section

open MeasureTheory Set Function
open BL (linearExtensions)
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace CP.Stanley

section NoOrder

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The unit cube. -/
def cube (β : Type*) : Set (β → ℝ) := {f | ∀ i, 0 ≤ f i ∧ f i ≤ 1}

/-- The open simplex attached to an ordering `σ`. -/
def Δ {m : ℕ} (σ : β ≃ Fin m) : Set (β → ℝ) := {f | f ∈ cube β ∧ ∀ i j, σ i < σ j → f i < f j}

/-- Points with two equal coordinates. -/
def Ties (β : Type*) : Set (β → ℝ) := {f | ∃ i j, i ≠ j ∧ f i = f j}

lemma volume_cube : volume (cube β) = 1 := by
  have : cube β = Set.pi univ (fun _ => Icc (0:ℝ) 1) := by
    ext f; simp only [cube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  rw [this, volume_pi_pi]; simp

lemma ties_null : volume (Ties β) = 0 := by
  have : Ties β = ⋃ i : β, ⋃ j : β, ⋃ (_ : i ≠ j),
      ((LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) j)) : Set (β → ℝ)) := by
    ext f; simp [Ties, sub_eq_zero]
  rw [this]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
  apply Measure.addHaar_submodule
  intro htop
  have hmem : (Pi.single i 1 : β → ℝ) ∈
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) j) := by
    rw [htop]; exact Submodule.mem_top
  simp [Ne.symm hij] at hmem

lemma measurableSet_Δ {m : ℕ} (σ : β ≃ Fin m) : MeasurableSet (Δ σ) := by
  have : Δ σ = (⋂ i, {f : β → ℝ | 0 ≤ f i} ∩ {f | f i ≤ 1}) ∩
      ⋂ i, ⋂ j, {f : β → ℝ | σ i < σ j → f i < f j} := by
    ext f; simp [Δ, cube, forall_and]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)
  · by_cases h : σ i < σ j
    · simpa [h] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [h]

lemma Δ_disjoint {m : ℕ} {σ σ' : β ≃ Fin m} (h : σ ≠ σ') : Disjoint (Δ σ) (Δ σ') := by
  rw [Set.disjoint_left]
  rintro f ⟨_, hf⟩ ⟨_, hf'⟩
  apply h
  have hmono : StrictMono (σ.symm.trans σ') := by
    intro a b hab
    have h1 := hf (σ.symm a) (σ.symm b) (by simpa using hab)
    simp only [Equiv.trans_apply]
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hlt | heq
    · exact absurd (hf' _ _ hlt) (not_lt.2 h1.le)
    · have := σ'.injective heq
      rw [this] at h1
      exact lt_irrefl _ h1
  have hid : (σ.symm.trans σ' : Fin m → Fin m) = id := by
    refine (StrictMono.range_inj_of_wellFoundedLT hmono strictMono_id).1 ?_
    rw [Set.range_id]
    exact (σ.symm.trans σ').surjective.range_eq
  ext i
  have := congrFun hid (σ i)
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, id] at this
  rw [this]

/-- Every point without ties is ranked by some `σ`. -/
lemma exists_rank {m : ℕ} (hm : Fintype.card β = m) (f : β → ℝ) (hf : Injective f) :
    ∃ σ : β ≃ Fin m, ∀ i j, σ i < σ j ↔ f i < f j := by
  let _ : LinearOrder β := LinearOrder.lift' f hf
  let e := (Fintype.orderIsoFinOfCardEq β hm).symm
  exact ⟨e.toEquiv, fun i j => e.lt_iff_lt⟩

lemma injective_of_notMem_ties {f : β → ℝ} (h : f ∉ Ties β) : Injective f := by
  intro i j hij
  by_contra hne
  exact h ⟨i, j, hne, hij⟩

lemma mem_iUnion_Δ {m : ℕ} (hm : Fintype.card β = m) {f : β → ℝ} (hc : f ∈ cube β)
    (ht : f ∉ Ties β) : ∃ σ : β ≃ Fin m, f ∈ Δ σ := by
  obtain ⟨σ, hσ⟩ := exists_rank hm f (injective_of_notMem_ties ht)
  exact ⟨σ, hc, fun i j h => (hσ i j).1 h⟩

/-- All simplices have the same volume. -/
lemma volume_Δ_eq {m : ℕ} (σ σ₀ : β ≃ Fin m) : volume (Δ σ) = volume (Δ σ₀) := by
  set π : β ≃ β := σ.trans σ₀.symm
  have hmp := volume_preserving_arrowCongr' (β₁ := ℝ) π (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  have hpre : (MeasurableEquiv.arrowCongr' π (MeasurableEquiv.refl ℝ)) ⁻¹' (Δ σ₀) = Δ σ := by
    ext f
    simp only [Set.mem_preimage, Δ, cube, Set.mem_ofPred_eq]
    have happ : ∀ i, (MeasurableEquiv.arrowCongr' π (MeasurableEquiv.refl ℝ)) f i = f (π.symm i) :=
      fun i => rfl
    simp only [happ]
    constructor
    · rintro ⟨hb, ho⟩
      refine ⟨fun i => by simpa using hb (π i), fun i j hij => ?_⟩
      have := ho (π i) (π j)
      simp only [Equiv.symm_apply_apply] at this
      apply this
      simpa [π] using hij
    · rintro ⟨hb, ho⟩
      refine ⟨fun i => hb _, fun i j hij => ho _ _ ?_⟩
      simpa [π] using hij
  rw [← hpre, hmp.measure_preimage (measurableSet_Δ σ₀).nullMeasurableSet]

end NoOrder

section Order

open Classical

variable {β : Type*} [Fintype β] [DecidableEq β] [PartialOrder β]

/-- The order polytope. -/
def OP (β : Type*) [PartialOrder β] : Set (β → ℝ) :=
  {f | (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ ∀ i j, i ≤ j → f i ≤ f j}

lemma Δ_subset_OP {m : ℕ} {σ : β ≃ Fin m} (hσ : σ ∈ (linearExtensions : Finset (β ≃ Fin m))) : Δ σ ⊆ OP β := by
  rintro f ⟨hb, ho⟩
  refine ⟨hb, fun i j hij => ?_⟩
  rcases hij.lt_or_eq with h | h
  · exact (ho i j ((Finset.mem_filter.1 hσ).2 i j h)).le
  · rw [h]

lemma mem_LE_of_mem {m : ℕ} {σ : β ≃ Fin m} {f : β → ℝ} (hf : f ∈ OP β) (hσ : f ∈ Δ σ) :
    σ ∈ (linearExtensions : Finset (β ≃ Fin m)) := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i j hij => ?_⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with hlt | heq
  · exact absurd (hf.2 i j hij.le) (not_le.2 (hσ.2 j i hlt))
  · exact hij.ne (σ.injective heq).symm

/-- **Stanley's formula.** -/
theorem stanley {m : ℕ} (hm : Fintype.card β = m) :
    (Nat.card {g : β ≃ Fin m // ∀ i j, i < j → g i < g j} : ℝ≥0∞) =
      (m.factorial : ℝ≥0∞) * volume (OP β) := by
  classical
  set σ₀ : β ≃ Fin m := Fintype.equivFinOfCardEq hm
  set c := volume (Δ σ₀)
  have hall : ∀ σ : β ≃ Fin m, volume (Δ σ) = c := fun σ => volume_Δ_eq σ σ₀
  have hdisj : (↑(Finset.univ : Finset (β ≃ Fin m)) : Set (β ≃ Fin m)).PairwiseDisjoint Δ :=
    fun σ _ σ' _ h => Δ_disjoint h
  -- the whole cube
  have hU : volume (⋃ σ ∈ (Finset.univ : Finset (β ≃ Fin m)), Δ σ) = 1 := by
    apply le_antisymm
    · rw [← volume_cube (β := β)]
      exact measure_mono (Set.iUnion₂_subset fun σ _ => fun f hf => hf.1)
    · calc (1 : ℝ≥0∞) = volume (cube β) := volume_cube.symm
        _ ≤ volume ((⋃ σ ∈ (Finset.univ : Finset (β ≃ Fin m)), Δ σ) ∪ Ties β) := by
            refine measure_mono fun f hf => ?_
            by_cases ht : f ∈ Ties β
            · exact Or.inr ht
            · obtain ⟨σ, hσ⟩ := mem_iUnion_Δ hm hf ht
              exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ σ)) hσ)
        _ ≤ volume (⋃ σ ∈ (Finset.univ : Finset (β ≃ Fin m)), Δ σ) + volume (Ties β) :=
            measure_union_le _ _
        _ = volume (⋃ σ ∈ (Finset.univ : Finset (β ≃ Fin m)), Δ σ) := by rw [ties_null, add_zero]
  rw [measure_biUnion_finset hdisj (fun σ _ => measurableSet_Δ σ)] at hU
  simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU
  rw [Fintype.card_equiv σ₀, hm] at hU
  -- the order polytope
  have hOP : volume (OP β) = volume (⋃ σ ∈ (linearExtensions : Finset (β ≃ Fin m)), Δ σ) := by
    apply le_antisymm
    · calc volume (OP β) ≤ volume ((⋃ σ ∈ (linearExtensions : Finset (β ≃ Fin m)), Δ σ) ∪ Ties β) := by
            refine measure_mono fun f hf => ?_
            by_cases ht : f ∈ Ties β
            · exact Or.inr ht
            · obtain ⟨σ, hσ⟩ := mem_iUnion_Δ hm hf.1 ht
              exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 (mem_LE_of_mem hf hσ)) hσ)
        _ ≤ volume (⋃ σ ∈ (linearExtensions : Finset (β ≃ Fin m)), Δ σ) + volume (Ties β) := measure_union_le _ _
        _ = volume (⋃ σ ∈ (linearExtensions : Finset (β ≃ Fin m)), Δ σ) := by rw [ties_null, add_zero]
    · exact measure_mono (Set.iUnion₂_subset fun σ hσ => Δ_subset_OP hσ)
  have hdisj' : (↑(linearExtensions : Finset (β ≃ Fin m)) : Set (β ≃ Fin m)).PairwiseDisjoint Δ :=
    fun σ _ σ' _ h => Δ_disjoint h
  rw [hOP, measure_biUnion_finset hdisj' (fun σ _ => measurableSet_Δ σ)]
  simp only [hall, Finset.sum_const, nsmul_eq_mul]
  have hcard : Nat.card {g : β ≃ Fin m // ∀ i j, i < j → g i < g j} = (linearExtensions : Finset (β ≃ Fin m)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hcard, ← mul_assoc, mul_comm (m.factorial : ℝ≥0∞), mul_assoc, hU, mul_one]

end Order

end CP.Stanley
