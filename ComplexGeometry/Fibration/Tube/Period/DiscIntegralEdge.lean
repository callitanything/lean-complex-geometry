module

import ComplexGeometry.Fibration.Tube.Period.DiscIntegralLift
import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeValues
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge

/-!
# A common multiple on the intersection with the regular locus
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

variable (b : U) (i : ∀ y ∈ U, y ≠ b.val → y ∈ V)
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))

include i hc hi

variable [ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(M, B)) U)]

theorem exists_integralTubeEdge_of_integralFrame
    {ι : Type*} [Finite ι] (z : ι → integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V) :
    ∃ (n : ℕ) (_ : 0 < n) (x : ι → integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) U),
      ∀ j, integralFirstRestrict _ (inf_le_left : U ⊓ V ≤ U) (integralTubeEdge _ U (x j)) =
        n • integralFirstRestrict _ (inf_le_right : U ⊓ V ≤ V) (z j) := by
  obtain ⟨n, hn, x, hx⟩ := exists_integralTubeClasses_of_integralFrame hp hpr hs e hd h b i hc hi z
  refine ⟨n, hn, x, ?_⟩
  intro j
  have he := (integralTubeEdge_restrict_iff ⟨p, hp.continuous⟩ hpr (x j) (n • z j)).2 (by
    intro a ha
    simpa only [map_nsmul] using hx j a ha)
  simpa only [map_nsmul] using he

end ComplexGeometry
