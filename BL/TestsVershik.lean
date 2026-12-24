module

public import BL.Lattice

/-!
# Tests of the definitions used for Vershik's conjecture

The sets which are proved to be closed are not empty.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BL.Fid

variable {P : Type*} [PartialOrder P]

/-- There is an ergodic central measure. -/
theorem exists_ergodic (hP : LocallyFinitePoset P) :
    ∃ μ : ProbabilityMeasure (Path P), ErgodicCentral μ := by
  have := hP.countable
  have := compactSpace_path hP
  obtain ⟨c, hc⟩ := exists_label (P := P)
  have : TopologicalSpace.MetrizableSpace (Path P) := (enc_emb hP hc).isEmbedding.metrizableSpace
  have : SecondCountableTopology (Path P) := (enc_emb hP hc).isEmbedding.secondCountableTopology
  obtain ⟨p⟩ := exists_path hP
  obtain ⟨μ, φ, hφ, h⟩ := CompactSpace.tendsto_subseq fun n => pathLaw p n
  exact ⟨μ, (ergodic_iff_limit hP μ).2 ⟨φ, fun _ => p, hφ.tendsto_atTop, h⟩⟩

/-- There is an extreme normalized trace. -/
theorem exists_extreme_trace (hP : LocallyFinitePoset P) :
    (extremePoints ℝ {φ : Vtx P → ℝ | IsTrace φ}).Nonempty := by
  rw [extreme_traces_eq hP]
  obtain ⟨μ, h⟩ := exists_ergodic hP
  exact ⟨_, μ, h, rfl⟩

end BL.Fid
