module

public import BL.Traces

/-!
# Vershik's conjecture for graded graphs given by distributive lattices

Vershik states his conjecture for a Bratteli diagram which is the Hasse diagram of a distributive
lattice `L`. This file derives that form: by Birkhoff's representation, `L` is the lattice of the
finite down-sets of the poset of its join-irreducible elements.
-/

@[expose] public section

open Set Filter Topology

namespace BL

open Classical

section
variable {P : Type*} [PartialOrder P]

lemma edge_iff_covBy (D D' : Vtx P) : Edge D D' ↔ D ⋖ D' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨lt_of_le_of_ne h1 fun h => by rw [h] at h2; omega, fun E h3 h4 => ?_⟩
    have h5 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h3.le, fun h => h3.ne (Subtype.ext h)⟩)
    have h6 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h4.le, fun h => h4.ne (Subtype.ext h)⟩)
    omega
  · rintro ⟨h1, h2⟩
    have hss : D.1 ⊂ D'.1 := Finset.ssubset_iff_subset_ne.2 ⟨h1.le, fun h => h1.ne (Subtype.ext h)⟩
    have hne : (D'.1 \ D.1).Nonempty := Finset.sdiff_nonempty.2 hss.2
    obtain ⟨y, hy⟩ := (D'.1 \ D.1).exists_minimal hne
    have hy1 := Finset.mem_sdiff.1 hy.1
    have hl : IsLowerSet ((insert y D.1 : Finset P) : Set P) := by
      intro a b hba ha
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at ha ⊢
      rcases ha with rfl | ha
      · by_cases hb : b ∈ D.1
        · exact Or.inr hb
        · exact Or.inl (le_antisymm hba (hy.2 (Finset.mem_sdiff.2 ⟨D'.2 hba hy1.1, hb⟩) hba))
      · exact Or.inr (D.2 hba ha)
    let E : Vtx P := ⟨insert y D.1, hl⟩
    have h3 : D < E := lt_of_le_of_ne (Finset.subset_insert _ _) fun h =>
      hy1.2 (by rw [h]; exact Finset.mem_insert_self _ _)
    have h4 : E ≤ D' := Finset.insert_subset hy1.1 h1.le
    have h5 : E = D' := by
      by_contra hne; exact h2 h3 (lt_of_le_of_ne h4 hne)
    exact ⟨h1.le, by rw [← h5]; exact Finset.card_insert_of_notMem hy1.2⟩

end

section Lattice
variable {L : Type*} [DistribLattice L] [OrderBot L]

/-- The poset of the join-irreducible elements of `L`. -/
abbrev Irr (L : Type*) [DistribLattice L] : Type _ := {a : L // SupIrred a}

variable (hL : BratteliLattice L)
include hL

lemma irr_finite (x : L) : {a : Irr L | a.1 ≤ x}.Finite :=
  Finite.preimage Subtype.val_injective.injOn (hL.finite_Iic x)

/-- The down-set of the join-irreducible elements below `x`. -/
noncomputable def toVtx (x : L) : Vtx (Irr L) :=
  ⟨(irr_finite hL x).toFinset, fun a b hba ha => by
    simp only [Finite.coe_toFinset, mem_ofPred_eq] at ha ⊢; exact le_trans hba ha⟩

lemma mem_toVtx (x : L) (a : Irr L) : a ∈ (toVtx hL x).1 ↔ a.1 ≤ x := by simp [toVtx]

lemma wf : WellFoundedLT L := by
  refine ⟨fun x => ?_⟩
  have key : ∀ n (x : L), (hL.finite_Iic x).toFinset.card = n → Acc (· < ·) x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      refine Acc.intro x fun y hy => ih _ ?_ y rfl
      rw [← hx]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, ?_, ?_⟩)
      · simp only [Finite.mem_toFinset, mem_Iic] at hz ⊢; exact hz.trans hy.le
      · simp
      · simpa using hy.not_ge
  exact key _ x rfl

lemma sup_irr (x : L) : ((toVtx hL x).1.sup fun a => a.1) = x := by
  have := wf hL
  refine le_antisymm (Finset.sup_le fun a ha => (mem_toVtx hL x a).1 ha) ?_
  obtain ⟨s, hs, h⟩ := exists_supIrred_decomposition x
  rw [← hs]
  refine Finset.sup_le fun b hb => ?_
  exact Finset.le_sup (f := fun a : Irr L => a.1) (b := ⟨b, h hb⟩)
    ((mem_toVtx hL _ _).2 (Finset.le_sup (f := id) hb))

/-- **Birkhoff's representation** for `L`. -/
noncomputable def birkhoff : L ≃o Vtx (Irr L) where
  toFun := toVtx hL
  invFun D := D.1.sup fun a => a.1
  left_inv := sup_irr hL
  right_inv D := by
    refine Subtype.ext (Finset.ext fun a => ?_)
    rw [mem_toVtx]
    constructor
    · intro h
      obtain ⟨b, hb, hab⟩ := (a.2.supPrime.le_finset_sup).1 h
      exact D.2 hab hb
    · intro h; exact Finset.le_sup (f := fun a : Irr L => a.1) h
  map_rel_iff' {x y} := by
    constructor
    · intro h
      rw [← sup_irr hL x, ← sup_irr hL y]
      exact Finset.sup_mono h
    · intro h a ha
      exact (mem_toVtx hL y a).2 (((mem_toVtx hL x a).1 ha).trans h)

lemma irr_locallyFinite : LocallyFinitePoset (Irr L) where
  infinite := by
    by_contra h
    have hf : Finite (Irr L) := not_infinite_iff_finite.1 h
    have : Fintype (Irr L) := Fintype.ofFinite _
    let T : Vtx (Irr L) := ⟨Finset.univ, by simpa using isLowerSet_univ⟩
    obtain ⟨y, hy⟩ := hL.exists_cover ((birkhoff hL).symm T)
    have : birkhoff hL y ≤ T := Finset.subset_univ _
    exact absurd ((OrderIso.le_symm_apply _).2 this) hy.lt.not_ge
  finite_Iic a := (irr_finite hL a.1).subset fun b hb => hb
  finite_level n := by
    have key : ∀ n, {D : Vtx (Irr L) | D.1.card = n}.Finite := by
      intro n
      induction n with
      | zero =>
        refine (finite_singleton (Vtx.empty : Vtx (Irr L))).subset fun D hD => ?_
        exact Subtype.ext (Finset.card_eq_zero.1 hD)
      | succ n ih =>
        have hcov : ∀ D : Vtx (Irr L), {D' | D ⋖ D'}.Finite := fun D => by
          refine ((hL.finite_covers ((birkhoff hL).symm D)).image (birkhoff hL)).subset ?_
          intro D' hD'
          exact ⟨(birkhoff hL).symm D', (apply_covBy_apply_iff (birkhoff hL).symm).2 hD', by simp⟩
        refine (ih.biUnion fun D _ => hcov D).subset fun D' hD' => ?_
        have hD' : D'.1.card = n + 1 := hD'
        obtain ⟨x, hx⟩ := D'.1.exists_maximal (Finset.card_pos.1 (by omega))
        have hl : IsLowerSet ((D'.1.erase x : Finset (Irr L)) : Set (Irr L)) := by
          intro a b hba ha
          simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_singleton_iff] at ha ⊢
          refine ⟨D'.2 hba ha.1, ?_⟩
          rintro rfl
          exact ha.2 (le_antisymm (hx.2 ha.1 hba) hba)
        have hcard : (D'.1.erase x).card = n := by rw [Finset.card_erase_of_mem hx.1, hD']; rfl
        refine mem_iUnion₂.2 ⟨⟨D'.1.erase x, hl⟩, hcard, (edge_iff_covBy _ _).1 ⟨Finset.erase_subset _ _, ?_⟩⟩
        rw [hD', hcard]
    refine ((key n).image Subtype.val).subset ?_
    rintro D ⟨h1, h2⟩
    exact ⟨⟨D, h1⟩, h2, rfl⟩

lemma trace_iff (φ : Vtx (Irr L) → ℝ) :
    IsLatticeTrace (φ ∘ birkhoff hL) ↔ IsTrace φ := by
  have hbot : birkhoff hL ⊥ = Vtx.empty := by
    refine le_antisymm ?_ (Finset.empty_subset _)
    exact ((birkhoff hL).le_symm_apply).1 bot_le
  have hsum : ∀ x, ∑ᶠ (y : L) (_ : x ⋖ y), (φ ∘ birkhoff hL) y =
      ∑ᶠ (D' : Vtx (Irr L)) (_ : Edge (birkhoff hL x) D'), φ D' := fun x => by
    refine finsum_eq_of_bijective (birkhoff hL) (birkhoff hL).bijective fun y => ?_
    simp only [edge_iff_covBy, apply_covBy_apply_iff, Function.comp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun D => ?_, ?_, fun D => ?_⟩
    · simpa using h1 ((birkhoff hL).symm D)
    · rw [← hbot]; exact h2
    · have := h3 ((birkhoff hL).symm D)
      rw [hsum] at this
      simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x => h1 _, by simp only [Function.comp, hbot, h2], fun x => ?_⟩
    rw [hsum]; exact h3 _

/-- **Vershik's Conjecture 1** (arXiv:1304.2193), for the Hasse diagram of a distributive lattice:
the extreme normalized traces form a set that is closed for pointwise convergence. -/
theorem vershik_conjecture1_lattice : IsClosed (extremePoints ℝ {φ : L → ℝ | IsLatticeTrace φ}) := by
  let T : (Vtx (Irr L) → ℝ) ≃ₗ[ℝ] (L → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ (birkhoff hL).toEquiv
  have hT : ∀ φ, T φ = φ ∘ birkhoff hL := fun φ => rfl
  let H : (Vtx (Irr L) → ℝ) ≃ₜ (L → ℝ) :=
    { T.toEquiv with
      continuous_toFun := continuous_pi fun x => continuous_apply _
      continuous_invFun := continuous_pi fun x => continuous_apply _ }
  have e : {φ : L → ℝ | IsLatticeTrace φ} = T '' {φ | IsTrace φ} := by
    ext ψ
    constructor
    · intro h
      obtain ⟨φ, rfl⟩ := T.surjective ψ
      exact ⟨φ, (trace_iff hL φ).1 h, rfl⟩
    · rintro ⟨φ, h, rfl⟩; exact (trace_iff hL φ).2 h
  rw [e, ← image_extremePoints]
  exact H.isClosedMap _ (vershik_conjecture1_traces (irr_locallyFinite hL))

end Lattice

end BL
