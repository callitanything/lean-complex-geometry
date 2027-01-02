module

public import ComplexGeometry.Curve.Sphere.Automorphism.Forms
public import ComplexGeometry.Curve.LinearSeries.PencilIsomorphism
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
import ComplexGeometry.Curve.Sphere.LineBundle.Picard
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts

/-!
# Fractional linear transformations on the whole Riemann sphere
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

/-- The projective action of the matrix with rows $(a,b)$ and $(c,d)$.
Both the pole and the point at infinity belong to the domain. -/
def fractionalLinear (a b c d : ℂ) (h : a * d - b * c ≠ 0) : RiemannSphere → RiemannSphere :=
  pencilMap (linearForm a b) (linearForm c d) ((commonZeros_linearForm_eq_empty_iff a b c d).mpr h)

variable {a b c d : ℂ} (h : a * d - b * c ≠ 0)

theorem fractionalLinear_eq_infinity_iff (z : RiemannSphere) :
    fractionalLinear a b c d h z = infinity ↔ (linearForm c d).val z = 0 :=
  pencilMap_eq_infinity_iff _ _ _

theorem fractionalLinear_eq_coe_iff (z : RiemannSphere) (w : ℂ) :
    fractionalLinear a b c d h z = ↑w ↔
      (linearForm a b).val z = w * (linearForm c d).val z :=
  pencilMap_eq_coe_iff _ _ _ w

theorem fractionalLinear_coe (z : ℂ) (hz : c * z + d ≠ 0) :
    fractionalLinear a b c d h ↑z = ↑((a * z + b) / (c * z + d)) := by
  rw [fractionalLinear_eq_coe_iff,linearForm_coe,linearForm_coe,div_mul_cancel₀ _ hz]

theorem fractionalLinear_infinity (hc : c ≠ 0) :
    fractionalLinear a b c d h infinity = ↑(a / c) := by
  rw [fractionalLinear_eq_coe_iff,linearForm_infinity,linearForm_infinity,div_mul_cancel₀ _ hc]

theorem contMDiff_fractionalLinear :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fractionalLinear a b c d h) :=
  contMDiff_pencilMap _ _ _

theorem fractionalLinear_biholomorphic :
    Bijective (fractionalLinear a b c d h) ∧
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (fractionalLinear a b c d h) := by
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (id : RiemannSphere → RiemannSphere) := contMDiff_id
  have hd : (hyperplane.pullback hi).degree = 1 := by
    rw [hyperplane.pullback_id,degree_hyperplane]
  obtain ⟨hb,hj⟩ := pencilMap_degree_one ((commonZeros_linearForm_eq_empty_iff a b c d).mpr h)
    hi hd
  exact ⟨hb,isLocalDiffeomorph_of_injective_mfderiv (contMDiff_fractionalLinear h) hj⟩

end ComplexGeometry.RiemannSphere
