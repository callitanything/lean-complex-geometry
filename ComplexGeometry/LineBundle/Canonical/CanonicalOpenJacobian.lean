module

public import ComplexGeometry.LineBundle.Canonical.CanonicalOpenEquiv
public import ComplexGeometry.LineBundle.Canonical.Jacobian
public import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Restriction of a canonical section agrees with the Jacobian isomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem jacobianIso_subtypeVal_sectionsEquiv (U : Opens M) (s : (canonicalLine E M).sectionsOn U) :
    (jacobianIso (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) U)).sectionsEquiv s =
      canonicalOpenEquiv E U s := by
  refine Subtype.ext (funext fun x ↦ ?_)
  change mapJacobian E (Subtype.val : U → M) x x.val x * s.val x = s.val x
  rw [mapJacobian_subtypeVal,one_mul]

end ComplexGeometry
