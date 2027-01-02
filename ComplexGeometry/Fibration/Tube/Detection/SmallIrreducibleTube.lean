module

import ComplexGeometry.Fibration.Tube.Integral.IrreducibleTube
import ComplexGeometry.Fibration.RegularValue.IsolatedCriticalDisc
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Arbitrarily small tubes with bijective restriction at all regular values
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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))
  (d : E ≃ₗ[ℂ] F × ℂ)
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) (regularValueOpen d hp hpr)}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hs hc h

theorem exists_disc_bijective_rationalPullback_tube (b : B)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b})) {W : Set B} (hw : W ∈ 𝓝 b) :
    ∃ U : Opens B, b ∈ U ∧ (U : Set B) ⊆ W ∧ Nonempty (↥U ≃ₜ ℂ) ∧
      (∀ x, p x ∈ U → p x ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) ∧
      ∀ a : U, (∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
        Bijective (RationalCohomology.pullback
          (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) ∧
        Bijective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube
          (⟨p, hp.continuous⟩ : C(M, B)) a)) ℚ 1) := by
  obtain ⟨U, hb, hU, ⟨e⟩, hd⟩ := exists_disc_off_criticalValues hp hpr b hw
  refine ⟨U, hb, hU, ⟨e⟩, hd, ?_⟩
  intro a ha
  exact ⟨bijective_rationalPullback_tube_curve hp hpr hs hc d h e ⟨b, hb⟩ hd hi a ha,
    bijective_pullConstant_regular_tube_curve hp hpr hs hc d h e ⟨b, hb⟩ hd hi a ha⟩

end ComplexGeometry
