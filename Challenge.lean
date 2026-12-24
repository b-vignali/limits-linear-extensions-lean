module

public import Mathlib

/-!
# Limits of uniform linear extensions are extremal

Statements from B. Vignali, *Limits of uniform linear extensions are extremal: proof of conjectures of
Brightwell–Luczak and Vershik* (2026), doi:10.5281/zenodo.25607296. This file imports Mathlib only.

An infinite partially ordered set grows by one element at a time, and no element is placed below an earlier one.
Its law is *order-invariant* if, given the finite order formed by the first `k` elements, all the orders in which
these elements could have been born are equally likely. Elements count as distinct even if their labels coincide.
Such a law is *extremal* if it is not a nontrivial mixture of two others. The theorems say that every weak limit of uniform random linear extensions of finite labeled posets,
with sizes tending to infinity, is extremal. This proves

* Conjecture 7.7 of G. Brightwell and M. Luczak, *Order-invariant measures on causal sets*, Ann. Appl. Probab. 21
  (2011), 1493–1536 (section 1 below);
* Conjecture 1 of A. M. Vershik, *Smooth and non-smooth AF-algebras and problem on invariant measures*,
  arXiv:1304.2193 (2013), for central measures (section 3) and for normalized traces (sections 4 and 5).

In section 1, "the paper", with its section numbers, is the article of Brightwell and Luczak. The numbers of theorems
and corollaries are those of the article of Vignali. Indices start at `0`. A trace of the AF-algebra is represented by its values on the vertices of the Bratteli
diagram (section 4). This correspondence is standard, and it is not formalized.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL

/-! ## 1. Order-invariant measures and Conjecture 7.7 of Brightwell and Luczak -/

/-- `r` is a suborder of the usual strict order of `ℕ`: a (strict) partial order on `ℕ` with
`r i j → i < j`. Irreflexivity and antisymmetry follow. -/
def IsSuborder (r : ℕ → ℕ → Bool) : Prop :=
  (∀ i j, r i j = true → i < j) ∧ ∀ i j k, r i j = true → r j k = true → r i k = true

/-- The outcome space `Ω` of the paper (§3): pairs of a sequence of labels in `[0,1]` and a
suborder of `ℕ`, a subspace of the product space `[0,1]^ℕ × {0,1}^(ℕ × ℕ)`. -/
def Om : Type := {p : (ℕ → unitInterval) × (ℕ → ℕ → Bool) // IsSuborder p.2}

/-- The topology of `Om` is induced by the product topology. -/
instance : TopologicalSpace Om := instTopologicalSpaceSubtype
/-- The events are those of the product `σ`-algebra; they are the Borel sets of `Om`. -/
instance : MeasurableSpace Om := Subtype.instMeasurableSpace
instance : BorelSpace Om := Subtype.borelSpace _

namespace Om

/-- The label `x_i`. -/
def lab (ω : Om) (i : ℕ) : unitInterval := ω.1.1 i

/-- The order `i <_ℕ j` carried by `ω`. -/
def rel (ω : Om) (i j : ℕ) : Bool := ω.1.2 i j

end Om

/-- A permutation of the first `k` integers, seen as a permutation of `ℕ` which fixes every
`i ≥ k` (this is `λ⁺` in the paper). -/
def lift (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm ℕ :=
  (Equiv.Perm.ofSubtype (p := fun i => i < k)).comp
    (Equiv.permCongrHom Fin.equivSubtype).toMonoidHom

/-- `s` is a linear extension of the restriction to the first `k` integers of the order of `ω`:
whenever `s a` is below `s b`, `a` comes before `b`. -/
def IsLinExt (k : ℕ) (r : Fin k → Fin k → Bool) (s : Equiv.Perm (Fin k)) : Prop :=
  ∀ a b, r (s a) (s b) = true → a < b

/-- The restriction of the order of `ω` to the first `k` integers. -/
def Om.res (ω : Om) (k : ℕ) (a b : Fin k) : Bool := ω.rel a b

theorem lift_lt {k : ℕ} (s : Equiv.Perm (Fin k)) (a : Fin k) : lift k s a = s a := by
  have h : ((a : ℕ)) < k := a.2
  simp only [lift, MonoidHom.comp_apply]
  refine (Equiv.Perm.ofSubtype_apply_of_mem (p := fun i => i < k) _ h).trans ?_
  simp [Equiv.permCongrHom, Fin.equivSubtype]

theorem lift_ge {k : ℕ} (s : Equiv.Perm (Fin k)) {a : ℕ} (h : k ≤ a) : lift k s a = a := by
  simp only [lift, MonoidHom.comp_apply]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simpa using h)

theorem lift_natural (ω : Om) {k : ℕ} {s : Equiv.Perm (Fin k)} (hs : IsLinExt k (ω.res k) s)
    (i j : ℕ) (h : ω.rel (lift k s i) (lift k s j) = true) : i < j := by
  rcases lt_or_ge i k with hi | hi <;> rcases lt_or_ge j k with hj | hj
  · have e1 := lift_lt s ⟨i, hi⟩
    have e2 := lift_lt s ⟨j, hj⟩
    simp only at e1 e2
    rw [e1, e2] at h
    exact hs ⟨i, hi⟩ ⟨j, hj⟩ h
  · exact hi.trans_le hj
  · have e2 := lift_lt s ⟨j, hj⟩
    simp only at e2
    rw [lift_ge s hi, e2] at h
    exact absurd ((ω.2.1 _ _ h).trans (s ⟨j, hj⟩).2) (not_lt.2 hi)
  · rw [lift_ge s hi, lift_ge s hj] at h
    exact ω.2.1 _ _ h

/-- `s⁺[ω]`: the outcome `(x_{s 1} x_{s 2} …, s⁺[<_ℕ])`, where `i (s⁺[<]) j ↔ s⁺ i < s⁺ j`. -/
def reorder (ω : Om) (k : ℕ) (s : Equiv.Perm (Fin k)) (hs : IsLinExt k (ω.res k) s) : Om :=
  ⟨(fun i => ω.lab (lift k s i), fun i j => ω.rel (lift k s i) (lift k s j)),
    lift_natural ω hs, fun _ _ _ h1 h2 => ω.2.2 _ _ _ h1 h2⟩

/-- The finite set of linear extensions of the order of the first `k` elements of `ω`. -/
noncomputable def linExts (k : ℕ) (r : Fin k → Fin k → Bool) : Finset (Equiv.Perm (Fin k)) :=
  open Classical in Finset.univ.filter (IsLinExt k r)

theorem mem_linExts {k : ℕ} {r : Fin k → Fin k → Bool} {s : Equiv.Perm (Fin k)} :
    s ∈ linExts k r ↔ IsLinExt k r s := by
  classical simp [linExts]

theorem one_mem_linExts (ω : Om) (k : ℕ) : (1 : Equiv.Perm (Fin k)) ∈ linExts k (ω.res k) :=
  mem_linExts.2 fun a b h => by simpa using ω.2.1 _ _ h

/-- `ν^k(·)(ω)` (§4): for an event `E`, `ν^k(E)(ω)` is the proportion of the linear extensions `s`
of the order of the first `k` elements such that `s⁺[ω] ∈ E`. As a measure: the uniform average
of the Dirac masses at the `s⁺[ω]`. -/
noncomputable def nuMeasure (k : ℕ) (ω : Om) : Measure Om :=
  ((linExts k (ω.res k)).card : ENNReal)⁻¹ •
    ∑ s ∈ (linExts k (ω.res k)).attach, Measure.dirac (reorder ω k s.1 (mem_linExts.1 s.2))

instance (k : ℕ) (ω : Om) : IsProbabilityMeasure (nuMeasure k ω) := by
  constructor
  have h : ((linExts k (ω.res k)).card : ENNReal) ≠ 0 := by
    simpa using Finset.ne_empty_of_mem (one_mem_linExts ω k)
  simp [nuMeasure, ENNReal.inv_mul_cancel h]

/-- `ν^k(·)(ω)` as a point of the space of probability measures, with the weak topology. -/
noncomputable def nu (k : ℕ) (ω : Om) : ProbabilityMeasure Om := ⟨nuMeasure k ω, inferInstance⟩

/-- The basic event `E(B_1 ⋯ B_k, <_[k])`. -/
def basicEvent (k : ℕ) (B : Fin k → Set unitInterval) (r : Fin k → Fin k → Bool) : Set Om :=
  {ω | (∀ a : Fin k, ω.lab a ∈ B a) ∧ ω.res k = r}

/-- `r` is a suborder of the usual strict order of `{1, …, k}`. -/
def IsFinSuborder (k : ℕ) (r : Fin k → Fin k → Bool) : Prop :=
  (∀ a b, r a b = true → a < b) ∧ ∀ a b c, r a b = true → r b c = true → r a c = true

/-- Order-invariance, condition (4) of the paper: for all Borel sets `B_1, …, B_k`, every suborder
`<` of `[k]` and every linear extension `s` of `<`,
`μ(E(B_1 ⋯ B_k, <)) = μ(E(B_{s 1} ⋯ B_{s k}, s[<]))`. -/
def OrderInvariant (μ : Measure Om) : Prop :=
  ∀ (k : ℕ) (B : Fin k → Set unitInterval) (r : Fin k → Fin k → Bool) (s : Equiv.Perm (Fin k)),
    (∀ a, MeasurableSet (B a)) → IsFinSuborder k r → IsLinExt k r s →
      μ (basicEvent k B r) = μ (basicEvent k (fun a => B (s a)) (fun a b => r (s a) (s b)))

/-- The requirement of §3 on causet measures: almost surely, no label is chosen twice. -/
def DistinctLabels (μ : Measure Om) : Prop :=
  μ {ω | ∃ i j, i ≠ j ∧ ω.lab i = ω.lab j} = 0

/-- An order-invariant (causet) measure of the paper, as a probability measure on `Ω`. -/
def IsOIM (μ : ProbabilityMeasure Om) : Prop :=
  OrderInvariant (μ : Measure Om) ∧ DistinctLabels (μ : Measure Om)

/-- `μ` is extremal in the class `C`: it is not a non-trivial convex combination of two members. -/
def ExtremalIn (C : ProbabilityMeasure Om → Prop) (μ : ProbabilityMeasure Om) : Prop :=
  C μ ∧ ∀ μ₁ μ₂ : ProbabilityMeasure Om, C μ₁ → C μ₂ → ∀ a b : NNReal, 0 < a → 0 < b → a + b = 1 →
    (μ : Measure Om) = a • (μ₁ : Measure Om) + b • (μ₂ : Measure Om) → μ₁ = μ ∧ μ₂ = μ

/-- `ω` generates `μ` (§7): `ν^k(·)(ω)` converges weakly to `μ`. The paper defines this for a fixed causal set, on
the space of its infinite sequences of elements whose initial segments are down-sets. This space maps continuously
to `Om`, and the map commutes with the rearrangements, so the hypothesis of the paper implies this one. -/
def Generates (ω : Om) (μ : ProbabilityMeasure Om) : Prop :=
  Tendsto (fun k => nu k ω) atTop (𝓝 μ)

/-- **Conjecture 7.7 of Brightwell and Luczak.** An order-invariant measure on causal sets that is generated by
one outcome `ω` is extremal among these measures. As in their paper, the labels are almost surely distinct
(see `IsOIM`). -/
theorem brightwell_luczak_conjecture (μ : ProbabilityMeasure Om) (hμ : IsOIM μ)
    (ω : Om) (hω : Generates ω μ) : ExtremalIn IsOIM μ := by
  sorry

/-! ## 2. Uniform linear extensions of finite posets -/

section Finite
open Classical

/-- The linear extensions of a finite poset `β` with `m` elements: the bijections `g` onto `{0, …, m - 1}`
with `g i < g j` whenever `i < j`. -/
noncomputable def linearExtensions {β : Type*} [Fintype β] [DecidableEq β] [PartialOrder β] {m : ℕ} :
    Finset (β ≃ Fin m) :=
  Finset.univ.filter fun g => ∀ i j, i < j → g i < g j

/-- Average of `f` over a finite set. -/
noncomputable def avg {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ S, f i) / S.card

/-- `Ξ_j`: the set of the first `j` elements of an ordering. -/
noncomputable def Dj {β : Type*} [Fintype β] {m : ℕ} (j : ℕ) (σ : β ≃ Fin m) : Finset β :=
  Finset.univ.filter fun x => (σ x : ℕ) < j

section Decoupling
variable {Q : Type*} [Fintype Q] [DecidableEq Q] [PartialOrder Q]

/-- The first `k` elements `ζ_1, …, ζ_k` of an ordering. -/
def first {N : ℕ} (k : ℕ) (hk : k ≤ N) (σ : Q ≃ Fin N) : Fin k → Q := fun a => σ.symm (Fin.castLE hk a)

/-- `E[f | Ξ_j]` at `σ`, for a uniform linear extension: the average of `f` over the linear extensions whose
first `j` elements form the same set as those of `σ`. -/
noncomputable def condE {N : ℕ} (j : ℕ) (f : (Q ≃ Fin N) → ℝ) (σ : Q ≃ Fin N) : ℝ :=
  avg ((linearExtensions : Finset (Q ≃ Fin N)).filter fun τ => Dj j τ = Dj j σ) f

/-- **Uniform decoupling** (Theorem 1.3). Let `Q` be any poset with `N` elements, `1 ≤ k ≤ j ≤ N`, and let `h`
be a function of the first `k` elements of a uniform linear extension of `Q`, with values in `[0, 1]`. Then
`E (E[h | Ξ_j] - E h)² ≤ k² (1/j - 1/N)`. The bound does not depend on `Q`. -/
theorem decoupling_bound {N k j : ℕ} (hN : Fintype.card Q = N) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hjN : j ≤ N) (h : (Fin k → Q) → ℝ) (h0 : ∀ u, 0 ≤ h u) (h1 : ∀ u, h u ≤ 1) :
    avg (linearExtensions : Finset (Q ≃ Fin N)) (fun σ =>
        (condE j (fun τ => h (first k (hkj.trans hjN) τ)) σ
          - avg (linearExtensions : Finset (Q ≃ Fin N)) fun τ => h (first k (hkj.trans hjN) τ)) ^ 2)
      ≤ (k : ℝ) ^ 2 * (1 / j - 1 / N) := by
  sorry

end Decoupling

section Poset
variable {Q : Type*} [Fintype Q] [PartialOrder Q]

/-- An outcome from its labels and its order. -/
def mkOm (x : ℕ → unitInterval) (r : ℕ → ℕ → Bool) (h : IsSuborder r) : Om := ⟨(x, r), h⟩

/-- The outcome which records a linear extension `σ` of a finite poset `Q` with labels `c`:
position `i < |Q|` carries the label of the `i`-th element, and the order of `Q` is read along `σ`.
Positions `≥ |Q|` carry the label `0` and no relation. -/
noncomputable def record (c : Q → unitInterval) (σ : Q ≃ Fin (Fintype.card Q))
    (hσ : σ ∈ (linearExtensions : Finset (Q ≃ Fin (Fintype.card Q)))) : Om :=
  mkOm (fun i => if h : i < Fintype.card Q then c (σ.symm ⟨i, h⟩) else 0)
    (fun i j => if h : i < Fintype.card Q ∧ j < Fintype.card Q then
      decide (σ.symm ⟨i, h.1⟩ < σ.symm ⟨j, h.2⟩) else false) (by
    have hm : ∀ x y : Q, x < y → σ x < σ y := (Finset.mem_filter.1 hσ).2
    constructor
    · intro i j h
      simp only at h
      split_ifs at h with hh
      · have := hm _ _ (of_decide_eq_true h)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
        exact this
    · intro i j k h1 h2
      simp only at h1 h2 ⊢
      split_ifs at h1 h2 with a b
      · rw [dite_eq_left ⟨a.1, b.2⟩]
        exact decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))

/-- `ν^Q`: the law of the record of a uniform linear extension of the finite labeled poset `Q`. -/
noncomputable def posetMeasure (c : Q → unitInterval) : Measure Om :=
  ((linearExtensions : Finset (Q ≃ Fin (Fintype.card Q))).card : ENNReal)⁻¹ •
    ∑ σ ∈ (linearExtensions : Finset (Q ≃ Fin (Fintype.card Q))).attach, Measure.dirac (record c σ.1 σ.2)

theorem linearExtensions_nonempty : (linearExtensions : Finset (Q ≃ Fin (Fintype.card Q))).Nonempty := by
  let _ : Fintype (LinearExtension Q) := ‹Fintype Q›
  let e : Fin (Fintype.card Q) ≃o LinearExtension Q := Fintype.orderIsoFinOfCardEq _ rfl
  let ι : Q ≃ LinearExtension Q := Equiv.refl Q
  refine ⟨ι.trans e.symm.toEquiv, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y hxy => ?_⟩⟩
  refine e.symm.strictMono (lt_of_le_of_ne ((toLinearExtension (α := Q)).monotone hxy.le) fun h => ?_)
  exact hxy.ne h

instance (c : Q → unitInterval) : IsProbabilityMeasure (posetMeasure c) := by
  constructor
  have h : ((linearExtensions : Finset (Q ≃ Fin (Fintype.card Q))).card : ENNReal) ≠ 0 := by
    exact_mod_cast linearExtensions_nonempty.card_pos.ne'
  simp [posetMeasure, ENNReal.inv_mul_cancel h]

/-- `ν^Q` as a point of the space of probability measures, with the weak topology. -/
noncomputable def posetLaw (c : Q → unitInterval) : ProbabilityMeasure Om :=
  ⟨posetMeasure c, inferInstance⟩

end Poset

/-- **Limits are extremal** (Theorem 1.2). Let `Q n` be finite posets with labels in `[0, 1]` and sizes tending to
infinity; they need not be related in any way. If the laws of their uniform linear extensions converge weakly to
`μ`, then `μ` is order-invariant and extremal. -/
theorem limits_of_posets_extremal (Q : ℕ → Type) [∀ n, Fintype (Q n)] [∀ n, PartialOrder (Q n)]
    (c : ∀ n, Q n → unitInterval) (hQ : Tendsto (fun n => Fintype.card (Q n)) atTop atTop)
    (μ : ProbabilityMeasure Om) (h : Tendsto (fun n => posetLaw (c n)) atTop (𝓝 μ)) :
    ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ := by
  sorry

/-- **Characterization** (Corollary 1.4). When repeated labels are allowed, the extremal order-invariant measures
are exactly the weak limits of uniform linear extensions of finite labeled posets with sizes tending to infinity. -/
theorem extremal_iff_limit_of_posets (μ : ProbabilityMeasure Om) :
    ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ ↔
      ∃ (Q : ℕ → Type) (_ : ∀ n, Fintype (Q n)) (_ : ∀ n, PartialOrder (Q n))
        (c : ∀ n, Q n → unitInterval), Tendsto (fun n => Fintype.card (Q n)) atTop atTop ∧
          Tendsto (fun n => posetLaw (c n)) atTop (𝓝 μ) := by
  sorry

/-- **Closedness** (Corollary 1.4). When repeated labels are allowed, the extremal order-invariant measures form a
weakly closed set. -/
theorem extremal_measures_closed :
    IsClosed {μ : ProbabilityMeasure Om | ExtremalIn (fun μ => OrderInvariant (μ : Measure Om)) μ} := by
  sorry

end Finite

/-! ## 3. Conjecture 1 of Vershik, for central measures

`Γ(P)` is the graded graph of the finite down-sets of a poset `P`: an edge adds one element. For `P = ℕ ^ d` it is
the `d`-dimensional Young graph. -/

section Paths
open Classical

/-- The hypotheses on the poset `P`: it is infinite, every element is above finitely many others,
and there are finitely many down-sets of each finite size. -/
structure LocallyFinitePoset (P : Type*) [PartialOrder P] : Prop where
  infinite : Infinite P
  finite_Iic : ∀ x : P, (Iic x).Finite
  finite_level : ∀ n : ℕ, {D : Finset P | IsLowerSet (D : Set P) ∧ D.card = n}.Finite

section Space
variable (P : Type*) [PartialOrder P]

/-- An infinite path from `∅` in `Γ(P)`: its vertex of level `n` is a down-set with `n` elements,
and consecutive vertices are nested. -/
def IsPath {P : Type*} [PartialOrder P] (p : ℕ → Finset P) : Prop :=
  ∀ n, IsLowerSet (p n : Set P) ∧ (p n).card = n ∧ p n ⊆ p (n + 1)

/-- The space of infinite paths. -/
def Path : Type _ := {p : ℕ → Finset P // IsPath p}

/-- The product topology, where the set of vertices is discrete. -/
instance : TopologicalSpace (Path P) :=
  TopologicalSpace.induced Subtype.val (@Pi.topologicalSpace ℕ (fun _ => Finset P) fun _ => ⊥)
instance : MeasurableSpace (Path P) := borel _
instance : BorelSpace (Path P) := ⟨rfl⟩

end Space

section Central
variable {P : Type*} [PartialOrder P]

/-- The cylinder of the paths which follow `p` up to level `n`. -/
def cyl (p : Path P) (n : ℕ) : Set (Path P) := {q | ∀ i ≤ n, q.1 i = p.1 i}

/-- A measure on paths is central if the probability of an initial segment depends only on its
endpoint. Equivalently, given all the vertices from level `n` on, the initial segment up to level `n` is uniform
(the definition of the article): apply the condition at all later levels, then a monotone class argument. -/
def Central (μ : Measure (Path P)) : Prop :=
  ∀ (n : ℕ) (p q : Path P), p.1 n = q.1 n → μ (cyl p n) = μ (cyl q n)

/-- The ergodic central measures: the extreme points of the set of central probability measures. -/
def ErgodicCentral (μ : ProbabilityMeasure (Path P)) : Prop :=
  Central (μ : Measure (Path P)) ∧ ∀ μ₁ μ₂ : ProbabilityMeasure (Path P),
    Central (μ₁ : Measure (Path P)) → Central (μ₂ : Measure (Path P)) →
    ∀ a b : NNReal, 0 < a → 0 < b → a + b = 1 →
      (μ : Measure (Path P)) = a • (μ₁ : Measure (Path P)) + b • (μ₂ : Measure (Path P)) →
        μ₁ = μ ∧ μ₂ = μ

/-- The paths which agree with `p` from level `N` on: a path from `∅` to the vertex `p N`, continued along `p`. -/
def tails (p : Path P) (N : ℕ) : Set (Path P) := {q | ∀ n ≥ N, q.1 n = p.1 n}

theorem tails_finite (p : Path P) (N : ℕ) : (tails p N).Finite := by
  have hs : ∀ q ∈ tails p N, ∀ i, i < N → q.1 i ∈ (p.1 N).powerset := fun q hq i hi => by
    rw [← hq N le_rfl, Finset.mem_powerset]
    exact monotone_nat_of_le_succ (fun n => (q.2 n).2.2) hi.le
  refine Set.finite_coe_iff.1 (Finite.of_injective (β := Fin N → (p.1 N).powerset)
    (fun q i => ⟨q.1.1 i, hs q.1 q.2 i i.2⟩) fun q q' h => Subtype.ext (Subtype.ext (funext fun n => ?_)))
  rcases lt_or_ge n N with hn | hn
  · exact congrArg Subtype.val (congrFun h ⟨n, hn⟩)
  · exact (q.2 n hn).trans (q'.2 n hn).symm

/-- The law of a uniform random path from `∅` to the vertex `p N`, continued along `p`. -/
noncomputable def pathMeasure (p : Path P) (N : ℕ) : Measure (Path P) :=
  ((tails_finite p N).toFinset.card : ENNReal)⁻¹ •
    ∑ q ∈ (tails_finite p N).toFinset, Measure.dirac q

instance (p : Path P) (N : ℕ) : IsProbabilityMeasure (pathMeasure p N) := by
  constructor
  have h : ((tails_finite p N).toFinset.card : ENNReal) ≠ 0 := by
    have hp : p ∈ (tails_finite p N).toFinset := (Finite.mem_toFinset _).2 fun _ _ => rfl
    exact_mod_cast Finset.card_ne_zero_of_mem hp
  simp [pathMeasure, ENNReal.inv_mul_cancel h]

/-- The same law, as a point of the space of probability measures, with the weak topology. -/
noncomputable def pathLaw (p : Path P) (N : ℕ) : ProbabilityMeasure (Path P) :=
  ⟨pathMeasure p N, inferInstance⟩

/-- **Conjecture 1 of Vershik, for central measures** (Corollary 1.5). For every poset `P` as in
`LocallyFinitePoset`, the ergodic central measures on the infinite paths of `Γ(P)` form a weakly closed set. -/
theorem vershik_conjecture_central (hP : LocallyFinitePoset P) :
    IsClosed {μ : ProbabilityMeasure (Path P) | ErgodicCentral μ} := by
  sorry

/-- **Characterization of the ergodic central measures** (Corollary 1.5). They are exactly the weak limits of
uniform random paths from `∅` to vertices of `Γ(P)` whose levels tend to infinity. -/
theorem ergodicCentral_iff_limit_of_paths (hP : LocallyFinitePoset P) (μ : ProbabilityMeasure (Path P)) :
    ErgodicCentral μ ↔ ∃ (ν : ℕ → ℕ) (p : ℕ → Path P), Tendsto ν atTop atTop ∧
      Tendsto (fun i => pathLaw (p i) (ν i)) atTop (𝓝 μ) := by
  sorry

end Central
end Paths

/-! ## 4. Conjecture 1 of Vershik, for traces

The normalized traces of the AF-algebra with Bratteli diagram `Γ(P)` correspond to the functions `φ ≥ 0` on the
vertices with `φ ∅ = 1` and `φ D = ∑ φ D'`, where `D'` runs through the vertices that follow `D`: `φ D` is the
value of the trace on a minimal projection of the matrix block of `D`. The indecomposable traces correspond to the
extreme points, and weak convergence of traces to pointwise convergence. -/

section Traces
open Classical

/-- The vertices of `Γ(P)`: the finite down-sets of `P`. -/
abbrev Vtx (P : Type*) [PartialOrder P] : Type _ := {D : Finset P // IsLowerSet (D : Set P)}

section
variable {P : Type*} [PartialOrder P]

/-- The edges of `Γ(P)`: `D'` is obtained from `D` by adding one element. -/
def Edge (D D' : Vtx P) : Prop := D.1 ⊆ D'.1 ∧ D'.1.card = D.1.card + 1

/-- The empty down-set. -/
def Vtx.empty : Vtx P := ⟨∅, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩

/-- Normalized nonnegative harmonic functions on `Γ(P)`, that is, normalized traces. -/
structure IsTrace (φ : Vtx P → ℝ) : Prop where
  nonneg : ∀ D, 0 ≤ φ D
  empty : φ Vtx.empty = 1
  harmonic : ∀ D, φ D = ∑ᶠ (D' : Vtx P) (_ : Edge D D'), φ D'

/-- **Conjecture 1 of Vershik, for traces** (Corollary 1.5). The extreme normalized traces on `Γ(P)` form a set
that is closed for pointwise convergence. -/
theorem vershik_conjecture_traces (hP : LocallyFinitePoset P) :
    IsClosed (extremePoints ℝ {φ : Vtx P → ℝ | IsTrace φ}) := by
  sorry

end

/-- **The Young graphs of all dimensions.** Conjecture 1 of Vershik for `P = ℕ ^ d`, `d ≥ 1`. -/
theorem vershik_conjecture_young (d : ℕ) (hd : 1 ≤ d) :
    IsClosed (extremePoints ℝ {φ : Vtx (Fin d → ℕ) → ℝ | IsTrace φ}) := by
  sorry

end Traces

/-! ## 5. Conjecture 1 of Vershik, for the Hasse diagram of a distributive lattice

This is the form in which Vershik states it. -/

section Lattice
variable {L : Type*} [DistribLattice L] [OrderBot L]

/-- Normalized nonnegative harmonic functions on the Hasse diagram of `L`, that is, normalized
traces of the AF-algebra with this Bratteli diagram. -/
structure IsLatticeTrace (φ : L → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ φ x
  bot : φ ⊥ = 1
  harmonic : ∀ x, φ x = ∑ᶠ (y : L) (_ : x ⋖ y), φ y

/-- The hypotheses on `L`: its Hasse diagram is a locally finite graded graph with one initial
vertex and no final vertex. -/
structure BratteliLattice (L : Type*) [DistribLattice L] [OrderBot L] : Prop where
  finite_Iic : ∀ x : L, (Iic x).Finite
  finite_covers : ∀ x : L, {y | x ⋖ y}.Finite
  exists_cover : ∀ x : L, ∃ y, x ⋖ y

/-- **Conjecture 1 of Vershik, for distributive lattices.** Let the Hasse diagram of the distributive lattice `L` be
a Bratteli diagram. Then its extreme normalized traces form a set that is closed for pointwise convergence. -/
theorem vershik_conjecture_lattice (hL : BratteliLattice L) :
    IsClosed (extremePoints ℝ {φ : L → ℝ | IsLatticeTrace φ}) := by
  sorry

end Lattice

end BL
