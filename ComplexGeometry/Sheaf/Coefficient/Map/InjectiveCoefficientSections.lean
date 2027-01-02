module

import ComplexGeometry.Sheaf.Fiber.Reduced.ReducedCoefficientValue
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantGluing

/-!
# Detecting classes with real coefficients on compact connected hypersurfaces
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [AddCommGroup P] (c : P →+ ℂ)

variable [T2Space M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  (hproper : IsProperMap f)
  (hz : ∀ b, IsAnalyticHypersurface E (f ⁻¹' {b}))
  (hc : ∀ b, IsPreconnected (f ⁻¹' {b}))

include hproper hz hc

theorem injective_coefficientFirstToHolomorphic (hi : Injective c) (hr : ∀ x, (c x).im = 0) :
    Injective (coefficientFirstToHolomorphic hf c) := by
  intro s t hst
  apply constantValue_ext (⟨f, hf.continuous⟩ : C(M, N))
    (injectiveResolution (GX (TopCat.of M) P)) hproper
  intro b hb
  let : CompactSpace ↥(f ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hproper.isCompact_preimage isCompact_singleton)
  let : PreconnectedSpace ↥(f ⁻¹' {b}) := Subtype.preconnectedSpace (hc b)
  apply (hz b).injective_H_one c hi hr
  have hh := congrArg (holomorphicFirstReducedValue hf b) hst
  rw [holomorphicFirstReducedValue_coefficientFirstToHolomorphic,
    holomorphicFirstReducedValue_coefficientFirstToHolomorphic] at hh
  exact hh

theorem injective_integralFirstToHolomorphic :
    Injective (integralFirstToHolomorphic hf) := by
  apply injective_coefficientFirstToHolomorphic hf (Int.castRingHom ℂ).toAddMonoidHom
    hproper hz hc
  · exact Int.cast_injective
  · intro x
    simp

end ComplexGeometry
