module

import ComplexGeometry.Fibration.RegularValue.IsolatedCriticalDisc
import ComplexGeometry.Fibration.Tube.Integral.TubeAnyRestriction
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Small tubes detected on any fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)

variable [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))

include hpr hs hc in
theorem exists_disc_injective_pullConstant_tube (b : B) {W : Set B} (hw : W ∈ 𝓝 b) :
    ∃ U : Opens B, b ∈ U ∧ (U : Set B) ⊆ W ∧ Nonempty (↥U ≃ₜ ℂ) ∧
      ∀ a : U, Injective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℚ 1) := by
  obtain ⟨U, hb, hU, ⟨e⟩, hd⟩ := exists_disc_off_criticalValues hp hpr b hw
  refine ⟨U, hb, hU, ⟨e⟩, ?_⟩
  intro a
  exact injective_pullConstant_tube_curve hp hpr hs e ⟨b, hb⟩ hd a hc

end ComplexGeometry
