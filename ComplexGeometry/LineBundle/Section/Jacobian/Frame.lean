module

import ComplexGeometry.LineBundle.Section.Differential.PowerFrame
public import ComplexGeometry.Algebra.AlternatingForm.WeightedWedge
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.LineBundle.Section.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.LineBundle.Section.Differential.ProductDifferential

/-!
# Change of frame for a weighted Jacobian
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable (k : Basis (Fin 2) ℂ E) (s t : H.sections) (u : (H.power n).sections)

theorem weightedWedge_coeff {i : ι} (hi : x ∈ H.domain i) :
    weightedWedge k n (H.coeff s.val i x) (H.coeff t.val i x) ((H.power n).coeff u.val i x)
      (modelDifferential E ℂ (H.coeff s.val i) x) (modelDifferential E ℂ (H.coeff t.val i) x)
      (modelDifferential E ℂ ((H.power n).coeff u.val i) x) =
      H.factor (H.indexAt x) i x ^ (n+2) *
        weightedWedge k n (s.val x) (t.val x) (u.val x)
      (sectionDifferential s x) (sectionDifferential t x) (sectionDifferential u x) := by
  let c := H.factor (H.indexAt x) i x
  let z := modelDifferential E ℂ (H.factor (H.indexAt x) i) x
  let h := c⁻¹ • z
  have hc : c ≠ 0 := H.factor_ne_zero (H.mem_domain x) hi
  have he (v : H.sections) :
      modelDifferential E ℂ (H.coeff v.val i) x =
        c • (sectionDifferential v x + v.val x • h) := by
    apply LinearMap.ext
    intro w
    rw [modelDifferential_coeff v hi]
    change c * _ + v.val x * z w = c * (sectionDifferential v x w +
      v.val x * (c⁻¹ * z w))
    field_simp
  have hu : modelDifferential E ℂ ((H.power n).coeff u.val i) x =
      c ^ n • (sectionDifferential u x + (n * u.val x) • h) := by
    apply LinearMap.ext
    intro w
    apply mul_left_cancel₀ hc
    rw [modelDifferential_power_coeff u hi]
    change c ^ n * (c * _ + n * u.val x * z w) =
      c * (c ^ n * (sectionDifferential u x w + n * u.val x * (c⁻¹ * z w)))
    field_simp
  have hv : (H.power n).coeff u.val i x = c ^ n * u.val x := by simp [coeff,power,c]
  rw [he s,he t,hu,hv]
  change weightedWedge k n (c * s.val x) (c * t.val x) _ _ _ _ = c ^ (n+2) * _
  rw [weightedWedge_change,pow_add,mul_comm (c ^ n)]

end ComplexGeometry.LineCocycle
