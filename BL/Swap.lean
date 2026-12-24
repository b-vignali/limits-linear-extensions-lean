module

public import BL.Main

/-!
# Order-invariance and adjacent exchanges

The exchange `s_i` of the paper: swap the `i`-th and `(i+1)`-st elements if they are incomparable.
A measure is order-invariant (condition (4) of Brightwell and Luczak) if and only if it is
invariant under all the `s_i` (their Theorem 6.2). So order-invariance is a closed condition.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL

open Classical

/-- The exchange of `i` and `i+1`, as a permutation of `ℕ`. -/
def sg (i : ℕ) : Equiv.Perm ℕ := Equiv.swap i (i + 1)

lemma sg_apply (i a : ℕ) : sg i a = if a = i then i + 1 else if a = i + 1 then i else a := by
  simp [sg, Equiv.swap_apply_def]

lemma sg_sg (i a : ℕ) : sg i (sg i a) = a := by simp [sg]

lemma sw_sub (ω : Om) {i : ℕ} (h : ¬ ω.rel i (i + 1) = true) :
    IsSuborder fun a b => ω.rel (sg i a) (sg i b) := by
  refine ⟨fun a b hab => ?_, fun _ _ _ h1 h2 => ω.2.2 _ _ _ h1 h2⟩
  have h1 : sg i a < sg i b := ω.2.1 _ _ hab
  by_contra hc
  have : sg i a = i ∧ sg i b = i + 1 := by
    rw [sg_apply, sg_apply] at h1 ⊢
    split_ifs at h1 ⊢ <;> omega
  have hab' : ω.rel (sg i a) (sg i b) = true := hab
  rw [this.1, this.2] at hab'
  exact h hab'

/-- The exchange `s_i` on outcomes. -/
noncomputable def sw (i : ℕ) (ω : Om) : Om :=
  if h : ω.rel i (i + 1) = true then ω
  else mkOm (fun a => ω.lab (sg i a)) (fun a b => ω.rel (sg i a) (sg i b)) (sw_sub ω h)

lemma sw_pos {i : ℕ} {ω : Om} (h : ω.rel i (i + 1) = true) : sw i ω = ω := dite_eq_left h

lemma sw_lab {i : ℕ} {ω : Om} (h : ¬ ω.rel i (i + 1) = true) (a : ℕ) :
    (sw i ω).lab a = ω.lab (sg i a) := by unfold sw; rw [dite_eq_right h]; rfl

lemma sw_rel {i : ℕ} {ω : Om} (h : ¬ ω.rel i (i + 1) = true) (a b : ℕ) :
    (sw i ω).rel a b = ω.rel (sg i a) (sg i b) := by unfold sw; rw [dite_eq_right h]; rfl

lemma sw_neg {i : ℕ} {ω : Om} (h : ¬ ω.rel i (i + 1) = true) : ¬ (sw i ω).rel i (i + 1) = true := by
  rw [sw_rel h, sg_apply, sg_apply]
  simp only [ite_true, Nat.succ_ne_self, ite_false]
  intro h'; have := ω.2.1 _ _ h'; omega

lemma sw_sw (i : ℕ) (ω : Om) : sw i (sw i ω) = ω := by
  by_cases h : ω.rel i (i + 1) = true
  · rw [sw_pos h, sw_pos h]
  · refine Om.ext' (fun a => ?_) fun a b => ?_
    · rw [sw_lab (sw_neg h), sw_lab h, sg_sg]
    · rw [sw_rel (sw_neg h), sw_rel h, sg_sg, sg_sg]

lemma cont_sw (i : ℕ) : Continuous (sw i) := by
  have hc : IsClopen {ω : Om | ω.rel i (i + 1) = true} :=
    (isClopen_discrete {true}).preimage (cont_rel i (i + 1))
  refine cont_mk (fun a => ?_) fun a b => ?_
  · have : (fun ω => (sw i ω).lab a) = fun ω : Om => if ω.rel i (i + 1) = true then ω.lab a
        else ω.lab (sg i a) := by
      funext ω
      by_cases h : ω.rel i (i + 1) = true
      · rw [sw_pos h, ite_eq_left h]
      · rw [sw_lab h, ite_eq_right h]
    rw [this]
    exact continuous_if (fun x hx => by
      rw [show frontier {ω : Om | ω.rel i (i + 1) = true} = ∅ from hc.frontier_eq] at hx
      exact absurd hx (notMem_empty _)) (cont_lab _).continuousOn (cont_lab _).continuousOn
  · have : (fun ω => (sw i ω).rel a b) = fun ω : Om => if ω.rel i (i + 1) = true then ω.rel a b
        else ω.rel (sg i a) (sg i b) := by
      funext ω
      by_cases h : ω.rel i (i + 1) = true
      · rw [sw_pos h, ite_eq_left h]
      · rw [sw_rel h, ite_eq_right h]
    rw [this]
    exact continuous_if (fun x hx => by
      rw [show frontier {ω : Om | ω.rel i (i + 1) = true} = ∅ from hc.frontier_eq] at hx
      exact absurd hx (notMem_empty _)) (cont_rel _ _).continuousOn (cont_rel _ _).continuousOn

/-- Invariance under the exchanges `s_i`. -/
def SwapInv (μ : Measure Om) : Prop := ∀ i, μ.map (sw i) = μ

/-! ### From exchanges to linear extensions -/

/-- `i` and `i+1` as an exchange of `Fin k`. -/
def fsg {k : ℕ} (i : ℕ) (hi : i + 1 < k) : Equiv.Perm (Fin k) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩

lemma fsg_val {k i : ℕ} (hi : i + 1 < k) (a : Fin k) : ((fsg i hi a : Fin k) : ℕ) = sg i a := by
  rw [sg_apply, fsg, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

lemma basic_swap {μ : Measure Om} {k i : ℕ} (hμ : μ.map (sw i) = μ) (hi : i + 1 < k)
    {B : Fin k → Set unitInterval} (hB : ∀ a, MeasurableSet (B a)) {r : Fin k → Fin k → Bool}
    (h : ¬ r ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true) (hr : IsFinSuborder k r) :
    μ (basicEvent k (fun a => B (fsg i hi a)) (rs' r (fsg i hi))) = μ (basicEvent k B r) := by
  have hm : MeasurableSet (basicEvent k (fun a => B (fsg i hi a)) (rs' r (fsg i hi))) := by
    have : basicEvent k (fun a => B (fsg i hi a)) (rs' r (fsg i hi)) =
        (⋂ a : Fin k, (fun ω : Om => ω.lab a) ⁻¹' B (fsg i hi a)) ∩ {ω | ω.res k = rs' r (fsg i hi)} := by
      ext ω; simp [basicEvent]
    rw [this]
    exact (MeasurableSet.iInter fun a => (cont_lab _).measurable (hB _)).inter (meas_res k _)
  conv_lhs => rw [← hμ]
  rw [Measure.map_apply (cont_sw i).measurable hm]
  congr 1
  ext ω
  have key : ∀ ω : Om, ¬ ω.rel i (i + 1) = true →
      (sw i ω ∈ basicEvent k (fun a => B (fsg i hi a)) (rs' r (fsg i hi)) ↔ ω ∈ basicEvent k B r) := by
    intro ω hω
    simp only [basicEvent, mem_ofPred_eq, sw_lab hω, funext_iff, Om.res, sw_rel hω, rs']
    simp only [← fsg_val hi]
    have hs : ∀ a, fsg i hi (fsg i hi a) = a := fun a => by simp [fsg]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => by simpa [hs] using h1 (fsg i hi a), fun a b => by
        simpa [hs] using h2 (fsg i hi a) (fsg i hi b)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => h1 _, fun a b => h2 _ _⟩
  rw [mem_preimage]
  by_cases hω : ω.rel i (i + 1) = true
  · rw [sw_pos hω]
    constructor
    · rintro ⟨-, h2⟩
      have e := congrFun (congrFun h2 ⟨i, by omega⟩) ⟨i + 1, hi⟩
      have e1 : r (fsg i hi ⟨i, by omega⟩) (fsg i hi ⟨i + 1, hi⟩) = true := by
        rw [← show ω.res k ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true from hω]; exact e.symm
      have e2 := Fin.lt_def.1 (hr.1 _ _ e1)
      rw [fsg_val, fsg_val, sg_apply, sg_apply] at e2
      simp at e2
    · rintro ⟨-, h2⟩
      exact absurd (by rw [← h2]; exact hω) h
  · exact key ω hω

lemma exists_descent {k : ℕ} {s : Equiv.Perm (Fin k)} (h : s ≠ 1) :
    ∃ (i : ℕ) (hi : i + 1 < k), s ⟨i + 1, hi⟩ < s ⟨i, by omega⟩ := by
  by_contra hc
  push Not at hc
  apply h
  have hm : StrictMono s := by
    rcases k with _ | k
    · intro a; exact a.elim0
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      exact lt_of_le_of_ne (hc i (by omega)) fun e => by
        have := s.injective e
        simp [Fin.ext_iff] at this
  ext a
  have h2 := Subsingleton.elim (hm.orderIsoOfSurjective s s.surjective) (OrderIso.refl (Fin k))
  exact congrArg Fin.val (DFunLike.congr_fun h2 a)

/-- Weight used for the induction on linear extensions. -/
def wt {k : ℕ} (s : Equiv.Perm (Fin k)) : ℕ := ∑ a : Fin k, (a : ℕ) * (s a : ℕ)

lemma wt_swap {k : ℕ} (s : Equiv.Perm (Fin k)) {i : ℕ} (hi : i + 1 < k)
    (h : s ⟨i + 1, hi⟩ < s ⟨i, by omega⟩) : wt s < wt (s * fsg i hi) := by
  have hne : (⟨i, by omega⟩ : Fin k) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
  unfold wt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, by omega⟩ : Fin k)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ (⟨i + 1, hi⟩ : Fin k)⟩),
    ← Finset.add_sum_erase (a := (⟨i, by omega⟩ : Fin k)) _ (fun a : Fin k => (a : ℕ) * ((s * fsg i hi) a : ℕ)) (Finset.mem_univ _),
    ← Finset.add_sum_erase (a := (⟨i + 1, hi⟩ : Fin k)) _ (fun a : Fin k => (a : ℕ) * ((s * fsg i hi) a : ℕ))
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)]
  have e : ∑ a ∈ (Finset.univ.erase (⟨i, by omega⟩ : Fin k)).erase ⟨i + 1, hi⟩, (a : ℕ) * ((s * fsg i hi) a : ℕ)
      = ∑ a ∈ (Finset.univ.erase (⟨i, by omega⟩ : Fin k)).erase ⟨i + 1, hi⟩, (a : ℕ) * (s a : ℕ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have h1 := Finset.ne_of_mem_erase ha
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    rw [Equiv.Perm.mul_apply, fsg, Equiv.swap_apply_of_ne_of_ne h2 h1]
  rw [e]
  have e1 : (s * fsg i hi) ⟨i, by omega⟩ = s ⟨i + 1, hi⟩ := by simp [fsg]
  have e2 : (s * fsg i hi) ⟨i + 1, hi⟩ = s ⟨i, by omega⟩ := by simp [fsg]
  rw [e1, e2]
  have := Fin.lt_def.1 h
  simp only
  nlinarith

lemma wt_le {k : ℕ} (s : Equiv.Perm (Fin k)) : wt s ≤ k * (k * k) := by
  unfold wt
  calc _ ≤ ∑ _a : Fin k, k * k := Finset.sum_le_sum fun a _ => Nat.mul_le_mul a.2.le (s a).2.le
    _ = _ := by simp

/-- Invariance under the exchanges of the first `k` elements implies condition (4) at level `k`. -/
theorem oiAt_of_swap {μ : Measure Om} {k : ℕ} (hμ : ∀ i, i + 1 < k → μ.map (sw i) = μ) :
    OIAt μ k := by
  intro B r s hB hr hs
  induction hn : k * (k * k) - wt s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h1 : s = 1
    · subst h1; rfl
    · obtain ⟨i, hi, hd⟩ := exists_descent h1
      have hneg : ¬ r (s ⟨i + 1, hi⟩) (s ⟨i, by omega⟩) = true := fun h => by
        have := Fin.lt_def.1 (hs _ _ h); simp at this
      have hneg' : ¬ r (s ⟨i, by omega⟩) (s ⟨i + 1, hi⟩) = true := fun h => by
        exact absurd (hr.1 _ _ h) (not_lt.2 hd.le)
      have hs' : IsLinExt k r (s * fsg i hi) := by
        intro a b hab
        have h2 := Fin.lt_def.1 (hs _ _ hab)
        rw [fsg_val, fsg_val] at h2
        by_contra hc
        rw [Fin.lt_def] at hc
        have h3 : (a : ℕ) = i + 1 ∧ (b : ℕ) = i := by
          rw [sg_apply, sg_apply] at h2
          split_ifs at h2 <;> omega
        have ha : a = ⟨i + 1, hi⟩ := Fin.ext h3.1
        have hb : b = ⟨i, by omega⟩ := Fin.ext h3.2
        rw [ha, hb] at hab
        simp only [Equiv.Perm.mul_apply, fsg, Equiv.swap_apply_left, Equiv.swap_apply_right] at hab
        exact hneg' hab
      have hw := wt_swap s hi hd
      have hw' := wt_le (s * fsg i hi)
      rw [ih _ (by omega) (s * fsg i hi) hs' rfl]
      exact basic_swap (hμ i hi) hi (fun a => hB (s a)) hneg' (rs'_sub hr hs)

/-- Invariance under exchanges implies condition (4). -/
theorem orderInvariant_of_swapInv {μ : Measure Om} (hμ : SwapInv μ) : OrderInvariant μ :=
  fun _ => oiAt_of_swap fun i _ => hμ i

/-- Condition (4) implies invariance under exchanges. -/
theorem swapInv_of_orderInvariant {μ : ProbabilityMeasure Om} (hμ : OrderInvariant (μ : Measure Om)) :
    SwapInv (μ : Measure Om) := by
  intro i
  let μ' : ProbabilityMeasure Om := ⟨(μ : Measure Om).map (sw i),
    (Measure.isProbabilityMeasure_map_iff (cont_sw i).measurable.aemeasurable).2 inferInstance⟩
  suffices h : μ' = μ from congrArg Subtype.val h
  refine eq_of_tr (k₀ := i + 2) fun f hf C hC k hk => ?_
  have hi : i + 1 < k := by omega
  have hint : ∀ g : Om → ℝ, Continuous g → (∀ ω, |g ω| ≤ C) → Integrable g (μ : Measure Om) :=
    fun g hg h => Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall h)
  have e : ∫ ω, f (tr k ω) ∂(μ' : Measure Om) = ∫ ω, f (tr k (sw i ω)) ∂(μ : Measure Om) :=
    integral_map (cont_sw i).measurable.aemeasurable (hf.comp (cont_tr k)).aestronglyMeasurable
  have p1 := sum_pattern k (hint (fun ω => f (tr k (sw i ω)))
    (hf.comp ((cont_tr k).comp (cont_sw i))) fun ω => hC _)
  have p2 := sum_pattern k (hint (fun ω => f (tr k ω)) (hf.comp (cont_tr k)) fun ω => hC _)
  rw [e, p1, p2]
  set P := Finset.univ.filter (IsFinSuborder k)
  have hs1 : ∀ r : Fin k → Fin k → Bool, IsFinSuborder k r → ¬ r ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true →
      IsLinExt k r (fsg i hi) := by
    intro r hr hneg a b hab
    have h1 := Fin.lt_def.1 (hr.1 _ _ hab)
    rw [fsg_val, fsg_val] at h1
    by_contra hc
    rw [Fin.lt_def] at hc
    have h3 : (a : ℕ) = i + 1 ∧ (b : ℕ) = i := by
      rw [sg_apply, sg_apply] at h1
      split_ifs at h1 <;> omega
    have ha : a = ⟨i + 1, hi⟩ := Fin.ext h3.1
    have hb : b = ⟨i, by omega⟩ := Fin.ext h3.2
    rw [ha, hb] at hab
    simp only [fsg, Equiv.swap_apply_left, Equiv.swap_apply_right] at hab
    exact hneg hab
  have hinv : fsg (k := k) i hi * fsg i hi = 1 := by ext a; simp [fsg]
  let g : (Fin k → Fin k → Bool) → Fin k → Fin k → Bool := fun r =>
    if r ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true then r else rs' r (fsg i hi)
  have hgneg : ∀ r, IsFinSuborder k r → ¬ r ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true →
      ¬ rs' r (fsg i hi) ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true := by
    intro r hr _ h
    simp only [rs', fsg, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    have := Fin.lt_def.1 (hr.1 _ _ h); simp at this
  have hgP : ∀ r ∈ P, g r ∈ P := by
    intro r hr
    have hr' := (Finset.mem_filter.1 hr).2
    by_cases h : r ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true
    · simp only [g, ite_eq_left h]; exact hr
    · simp only [g, ite_eq_right h]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rs'_sub hr' (hs1 r hr' h)⟩
  have hgg : ∀ r ∈ P, g (g r) = r := by
    intro r hr
    have hr' := (Finset.mem_filter.1 hr).2
    by_cases h : r ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true
    · simp only [g, ite_eq_left h]
    · simp only [g, ite_eq_right h, ite_eq_right (hgneg r hr' h)]
      funext a b
      change r ((fsg i hi * fsg i hi) a) ((fsg i hi * fsg i hi) b) = r a b
      rw [hinv]; rfl
  refine Finset.sum_bij' (fun r _ => g r) (fun r _ => g r) hgP hgP hgg hgg fun r hr => ?_
  have hr' := (Finset.mem_filter.1 hr).2
  by_cases h : r ⟨i, by omega⟩ ⟨i + 1, hi⟩ = true
  · simp only [g, ite_eq_left h]
    refine setIntegral_congr_fun (meas_res k r) fun ω hω => ?_
    have : ω.rel i (i + 1) = true := by
      have := congrFun (congrFun (show ω.res k = r from hω) ⟨i, by omega⟩) ⟨i + 1, hi⟩
      exact this.trans h
    simp only [sw_pos this]
  · simp only [g, ite_eq_right h]
    have e1 := piece (hμ k) hf le_rfl hr' (hs1 r hr' h)
    rw [show (∫ ω in {ω | ω.res k = rs' r (fsg i hi)}, f (tr k ω) ∂(μ : Measure Om)) =
      ∫ ω in {ω | ω.res k = rs' r (fsg i hi)}, f (wd ω fun a : Fin k =>
        ((1 : Equiv.Perm (Fin k)) (Fin.castLE le_rfl a) : ℕ)) ∂(μ : Measure Om) by simp only [wd_one le_rfl],
      ← e1]
    refine setIntegral_congr_fun (meas_res k r) fun ω hω => ?_
    have hneg : ¬ ω.rel i (i + 1) = true := by
      have := congrFun (congrFun (show ω.res k = r from hω) ⟨i, by omega⟩) ⟨i + 1, hi⟩
      intro hh; exact h (this.symm.trans hh)
    congr 1
    apply Om.ext'
    · intro a
      by_cases ha : a < k
      · have e2 : (tr k (sw i ω)).lab a = (sw i ω).lab a := by simp [tr, Om.lab, ha]
        rw [e2, sw_lab hneg]
        simp only [wd, Om.lab, dite_eq_left ha]
        rw [fsg_val]; rfl
      · simp [tr, wd, Om.lab, ha]
    · intro a b
      have hsub := (sw i ω).2.1 a b
      by_cases hab : a < b ∧ b < k
      · have e2 : (tr k (sw i ω)).rel a b = (sw i ω).rel a b := by simp [tr, Om.rel, hab.2]
        rw [e2, sw_rel hneg]
        simp only [wd, Om.rel, dite_eq_left hab]
        rw [fsg_val, fsg_val]; rfl
      · simp only [tr, wd, Om.rel, dite_eq_right hab]
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hab ⟨hsub hc.2, hc.1⟩

/-- **Theorem 6.2 of Brightwell and Luczak** for the Lean definitions. -/
theorem orderInvariant_iff (μ : ProbabilityMeasure Om) :
    OrderInvariant (μ : Measure Om) ↔ SwapInv (μ : Measure Om) :=
  ⟨swapInv_of_orderInvariant, orderInvariant_of_swapInv⟩

end BL
