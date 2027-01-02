module

public import ComplexGeometry.Sheaf.Coherent.Grauert
import ComplexGeometry.Sheaf.DirectImage.Vanishing.FiberExactness
import ComplexGeometry.Sheaf.Stein.SteinPair

/-!
# A cohomological dimension bound for a fiber with a two-open Stein cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Oka Oka.Grauert

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]

open Oka.Grauert.Resolution

variable [T2Space M] [FiniteDimensional ℂ E]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (hA : IsCoherent A)
  {U V W : Opens M} (J : InjectiveResolution A)

include hA in
theorem IsCoherent.exactOn_steinPair
    [SecondCountableTopology U] [SecondCountableTopology V]
    (hu : SteinOpen (holomorphicFunctions E M) U) (hv : SteinOpen (holomorphicFunctions E M) V)
    (n : ℕ) : ExactOn J (U ⊔ V) (n+1) := by
  let i : (U ⊓ V : Opens M) → U := fun x ↦ ⟨x.val,x.property.1⟩
  have hi : Topology.IsOpenEmbedding i :=
    (U.isOpen.isOpenEmbedding_subtypeVal.of_comp_iff i).mp
      (U ⊓ V : Opens M).isOpen.isOpenEmbedding_subtypeVal
  let := hi.isInducing.secondCountableTopology
  exact exact_union J (exactOn J _ (hA.acyclic_of_steinOpen hu _ (Nat.succ_pos _)))
    (exactOn J _ (hA.acyclic_of_steinOpen hv _ (Nat.succ_pos _)))
    (exactOn J _ (hA.acyclic_of_steinOpen (hu.inter hv) _ (Nat.succ_pos _)))

variable [IsManifold 𝓘(ℂ,E) ∞ M] {p : M → N}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)

include hA in
theorem IsCoherent.isZero_add_two_of_steinPair (hc : IsClosedMap p)
    (h : ∀ z : N, (∃ x : M, p ⁻¹' {z} = {x}) ∨
      ∀ W : Opens M, p ⁻¹' {z} ⊆ W → ∃ U V : Opens M,
        U ⊔ V ≤ W ∧ SecondCountableTopology U ∧ SecondCountableTopology V ∧
        SteinOpen (holomorphicFunctions E M) U ∧ SteinOpen (holomorphicFunctions E M) V ∧
        p ⁻¹' {z} ⊆ ↑(U ⊔ V : Opens M))
    (n : ℕ) : IsZero (ComplexGeometry.higherDirectImage hp A (n+2)) := by
  let J := injectiveResolution A
  apply isZero_higherDirectImage_of_exactAfter hp J hc (n+1)
  intro z W hz
  rcases h z with ⟨x,hx⟩|ht
  · rw [hx] at hz ⊢
    exact (hA.hasAcyclicPair_of_singleton (singleton_subset_iff.mp hz)).exactAfter J _
  · obtain ⟨U,V,i,hU,hV,hu,hv,hS⟩ := ht W hz
    refine ⟨U ⊔ V,i,hS,?_⟩
    exact (exactAfter_refl (hA.exactOn_steinPair J hu hv n)).mono le_rfl i

end ComplexGeometry
