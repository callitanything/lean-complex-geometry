module

public import ComplexGeometry.Sheaf.Stein.AcyclicPair
public import ComplexGeometry.Manifold.Chart.ChartCovers
public import Oka.SteinIntersections

/-!
# A two-open test for a coherent module near a fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Oka Oka.AnalyticSheaf Oka.Grauert

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {U V W P Q : Opens M}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M] [T2Space M]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
private theorem countable_of_le [SecondCountableTopology U] (i : V ≤ U) :
    SecondCountableTopology V := by
  let j : V → U := fun x ↦ ⟨x.val,i x.property⟩
  have he : Topology.IsOpenEmbedding j :=
    (U.isOpen.isOpenEmbedding_subtypeVal.of_comp_iff j).mp V.isOpen.isOpenEmbedding_subtypeVal
  exact he.isInducing.secondCountableTopology

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem IsCoherent.acyclic_of_steinOpen (hA : IsCoherent A)
    [SecondCountableTopology U] (h : SteinOpen (holomorphicFunctions E M) U) :
    Acyclic A U := by
  let := ChartedSpace.locallyCompactSpace E M
  let := U.isOpen.locallyCompactSpace
  exact (Stein.IsStein.cartan h (F := Stein.Open.restrict U A)
    (Stein.Open.coherent U hA)).2

theorem IsCoherent.hasAcyclicPair_of_singleton (hA : IsCoherent A)
    {x : M} (hx : x ∈ W) : HasAcyclicPair A {x} W := by
  obtain ⟨D,hd,hxD,hD⟩ := exists_secondCountable_open E hx
  obtain ⟨U,hu,hxU,hU⟩ := holomorphicFunctions_atlas E M x D hxD
  let := countable_of_le hu
  exact hasAcyclicPair_of_acyclic (hA.acyclic_of_steinOpen hU) (singleton_subset_iff.mpr hxU)
    (hu.trans hd)

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem IsCoherent.hasAcyclicPair_of_stein (hA : IsCoherent A)
    [SecondCountableTopology U] [SecondCountableTopology V]
    (hu : SteinOpen (holomorphicFunctions E M) U)
    (hv : SteinOpen (holomorphicFunctions E M) V)
    {S : Set M} (hw : U ⊔ V ≤ W) (hs : S ⊆ ↑(P ⊔ Q : Opens M))
    (i : P ≤ U) (j : Q ≤ V) (h : SplitsOnSmallerPair A i j) :
    HasAcyclicPair A S W := by
  let := countable_of_le (inf_le_left (a := U) (b := V))
  exact ⟨U,V,P,Q,hw,hA.acyclic_of_steinOpen hu,hA.acyclic_of_steinOpen hv,
    hA.acyclic_of_steinOpen (hu.inter hv),hs,i,j,h⟩

end ComplexGeometry
