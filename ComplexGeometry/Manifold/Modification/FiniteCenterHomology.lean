module

import ComplexGeometry.Manifold.Modification.PunctureHomology
import ComplexGeometry.Manifold.Modification.FiniteCenterCanonical
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
import ComplexGeometry.AnalyticSet.AnalyticLoci
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace

/-!
# Integral first homology under modifications with finite center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsModificationOffFinite

open Module

universe u

variable {E : Type*} {X Y : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [ConnectedSpace Y]
  [T1Space Y] {f : X → Y}

/-- Loops can avoid the inverse image of the center upstairs, and
deleting the center downstairs induces an isomorphism in degree one. -/
theorem bijective_firstHomology_map (h : IsModificationOffFinite E f) (d : 2 ≤ finrank ℂ E) :
    Bijective (FirstHomology.map (⟨f,h.holomorphic.continuous⟩ : C(X,Y))) := by
  obtain ⟨S,D,hS,hD,hs,ht,hd⟩ := h.exists_partialDiffeomorph
  let U : Opens X := ⟨D.source,D.open_source⟩
  let V : Opens Y := ⟨D.target,D.open_target⟩
  let j : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  let i : C(V,Y) := ⟨Subtype.val,continuous_subtypeVal⟩
  let e : U ≃ₜ V := D.toOpenPartialHomeomorph.toHomeomorphSourceTarget
  have ha : IsAnalyticSubset E (U : Set X)ᶜ := by
    change IsAnalyticSubset E D.sourceᶜ
    rw [hs,← preimage_compl,compl_compl]
    exact (isAnalyticSubset_of_closed_discrete hS.isClosed hS.isDiscrete).preimage h.holomorphic
  have hj : Surjective (FirstHomology.map j) := ha.surjective_firstHomology_map hd.nonempty
  have hi : Bijective (FirstHomology.map i) := by
    apply bijective_firstHomology_map_of_discrete d
    change IsDiscrete D.targetᶜ
    rw [ht,compl_compl]
    exact hS.isDiscrete
  let p : C(X,Y) := ⟨f,h.holomorphic.continuous⟩
  have hcom : p.comp j = i.comp e.toContinuousMap := by
    ext x
    exact congrFun hD.symm x.val
  have hb : Bijective (FirstHomology.map (p.comp j)) := by
    rw [hcom,show (⇑(FirstHomology.map (i.comp e.toContinuousMap))) =
        FirstHomology.map i ∘ FirstHomology.homeomorphEquiv e from
        funext (FirstHomology.map_comp _ _)]
    exact hi.comp (FirstHomology.homeomorphEquiv e).bijective
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := hj a
    obtain ⟨y,rfl⟩ := hj b
    apply congrArg (FirstHomology.map j)
    apply hb.injective
    rw [FirstHomology.map_comp,FirstHomology.map_comp]
    exact hab
  · intro a
    obtain ⟨x,hx⟩ := hb.surjective a
    exact ⟨FirstHomology.map j x,(FirstHomology.map_comp j p x).symm.trans hx⟩

theorem firstBettiNumber_eq (h : IsModificationOffFinite E f) (d : 2 ≤ finrank ℂ E) :
    firstBettiNumber X = firstBettiNumber Y :=
  bettiNumber_eq_of_equiv X (n := 1) (AddEquiv.ofBijective _ (h.bijective_firstHomology_map d))

end ComplexGeometry.IsModificationOffFinite
