module

import ComplexGeometry.Algebra.Character.ExactExponentialOrder
import ComplexGeometry.LineBundle.Exponential.Kernel
import ComplexGeometry.Sheaf.Comparison.Real.RealHolomorphic
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
public import ComplexGeometry.Topology.Period.Character.CochainCharacters

/-!
# Torsion in the exponential image from an integral class with a primitive period
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PicardGroup

open ANNS.AlgebraicTopology

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]

open Singular

theorem orderOf_exponentialClass_div (a : SingularCohomology X ℤ 1) (z : FirstHomology X)
    (ha : cohomologyOneEquiv X ℤ a z = 1) {n : ℕ} (hn : 0 < n) :
    orderOf (exponentialClass ((n : ℂ)⁻¹ •
      singularToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom 1 a)) = n := by
  let i := singularToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom 1
  let u : SingularCohomology X ℤ 1 →+ ℤ :=
    (AddMonoidHom.eval z).comp (cohomologyOneEquiv X ℤ).toAddMonoidHom
  have hx : n • ((n : ℂ)⁻¹ • i a) = i a := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  exact orderOf_of_primitive_period i (injective_integralToHolomorphic_one E X)
    (exponential E X) ker_exponential u (a := a) ha hx

end ComplexGeometry.PicardGroup
