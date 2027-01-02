module

import ComplexGeometry.Fibration.Tube.Disc.DiscPlaneCover
import ComplexGeometry.Fibration.Tube.Filling.IntegralTube
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# An integral frame on the regular locus controls each smaller disc and punctured disc
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) [SecondCountableTopology M]
  {V : Opens B} (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hs e hd h

theorem injective_rationalHomology_disc_of_integralFrame
    (i : U ≤ V) (a : U) :
    Injective (RationalHomology.map (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  let : SecondCountableTopology ↥U := e.secondCountableTopology
  obtain ⟨D⟩ := nonempty_planeCover_disc e a
  exact injective_rationalHomology_of_integralFrame hp hpr hs
    (fun x hx ↦ hd x (i hx)) (h.restrict _ _ i) a D

theorem injective_rationalHomology_puncturedDisc_of_integralFrame (b : U)
    {W : Opens B} (hw : ∀ y, y ∈ W ↔ y ∈ U ∧ y ≠ b.val)
    (i : W ≤ V) (a : W) :
    Injective (RationalHomology.map (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  let : SecondCountableTopology ↥U := e.secondCountableTopology
  have hWU : (W : Set B) ⊆ (U : Set B) := fun x hx ↦ ((hw x).mp hx).1
  let : SecondCountableTopology ↥W :=
    (Topology.IsEmbedding.subtypeVal.codRestrict (U : Set B) (fun x : W ↦ hWU x.property)).secondCountableTopology
  obtain ⟨D⟩ := nonempty_planeCover_puncturedDisc e b hw a
  exact injective_rationalHomology_of_integralFrame hp hpr hs
    (fun x hx ↦ hd x (i hx)) (h.restrict _ _ i) a D

end ComplexGeometry
