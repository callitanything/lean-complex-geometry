module

public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import TauCeti.AlgebraicTopology.Singular.Excision

/-!
# Local representatives of integral homology classes
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology

namespace ComplexGeometry.Singular

variable {X : Type} [TopologicalSpace X] {D K : Set X}

/-- The image of an integral cycle in the pair relative to the complement
of a closed set is represented uniquely in every open neighborhood. -/
theorem existsUnique_excisionLift (hD : IsOpen D) (hK : IsClosed K) (hs : K ⊆ D)
    {n : ℕ} (u : IntegralHomology X n) :
    ∃! t : ((TopPair.interPair (X := TopCat.of X) D Kᶜ).singularHomology
        integerCoefficients.{0} n : ModuleCat.{0} ℤ),
      (TopPair.ofSubset (X := TopCat.of X) Kᶜ).singularHomologyπ integerCoefficients.{0} n u =
        TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) D Kᶜ)
          integerCoefficients.{0} n t := by
  let e := TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) D Kᶜ)
    integerCoefficients.{0} n
  have : IsIso e := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    integerCoefficients.{0} (X := TopCat.of X) hD hK hs n
  let v := (TopPair.ofSubset (X := TopCat.of X) Kᶜ).singularHomologyπ integerCoefficients.{0} n u
  obtain ⟨t,ht⟩ := (ModuleCat.epi_iff_surjective e).mp inferInstance v
  refine ⟨t, ht.symm, ?_⟩
  intro t' ht'
  exact (ModuleCat.mono_iff_injective e).mp inferInstance (ht'.symm.trans ht.symm)

end ComplexGeometry.Singular
