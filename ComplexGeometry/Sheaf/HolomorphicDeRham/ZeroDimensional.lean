module

public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import ComplexGeometry.Sheaf.Cohomology.Scalar.ConstantBetti
import ComplexGeometry.Sheaf.HolomorphicDeRham.Constants

/-!
# Euler characteristics in dimension zero

On a compact complex manifold of dimension zero holomorphic functions are locally constant, so
the topological Euler characteristic is that of the structure sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HolomorphicDeRham

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- In dimension zero the topological Euler characteristic is that of the structure sheaf. -/
theorem eulerChar_eq_structure_of_subsingleton [Subsingleton E] :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    TauCeti.eulerChar X = structureEulerChar E X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  have h₀ : (firstComplex E X).g = 0 := by
    ext U s
    apply Subtype.ext
    funext y
    exact ContinuousLinearMap.ext fun v ↦ by
      rw [Subsingleton.elim v 0, map_zero, map_zero]
  have := (first_exact E X).2
  have : Epi (inclusion E X) := ((firstComplex E X).exact_iff_epi h₀).mp (first_exact E X).1
  have := isIso_of_mono_of_epi (inclusion E X)
  have h := (compatible_inclusion E X).eulerChar_eq
  rw [SheafScalars.eulerChar_constant (locallyContractible_of_real_model E X),
    SheafScalars.eulerChar_ofModule,
    ← moduleEulerChar_eq_of_iso (LineCocycle.trivialModuleIso E X)] at h
  exact h

end HolomorphicDeRham
end ComplexGeometry
