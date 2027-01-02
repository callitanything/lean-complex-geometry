module

import ComplexGeometry.Manifold.Product.PowerDifferential
import ComplexGeometry.LineBundle.Section.Differential.ProductDifferential
public import ComplexGeometry.LineBundle.Section.Ratio
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet

/-!
# Differentiating the coefficient in a power frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}

theorem sectionDifferential_powSection_scaled (s : H.sections) (n : ℕ) (x : M) (v : E) :
    s.val x * sectionDifferential (H.powSection s n) x v =
      n * s.val x ^ n * sectionDifferential s x v := by
  have he : (H.power n).coeff (H.powSection s n).val (H.indexAt x) =
      fun y ↦ (H.coeff s.val (H.indexAt x) y) ^ n := by
    funext y
    simp [coeff,power,mul_pow]
  have h := modelDifferential_pow_scaled (H.mem_sections_iff_at_index.mp s.property x) n v
  rw [H.coeff_indexAt,← he] at h
  exact h

theorem modelDifferential_power_coeff (u : (H.power n).sections)
    {i : ι} (hi : x ∈ H.domain i) (v : E) :
    H.factor (H.indexAt x) i x * modelDifferential E ℂ ((H.power n).coeff u.val i) x v =
      H.factor (H.indexAt x) i x ^ n *
      (H.factor (H.indexAt x) i x * sectionDifferential u x v +
        n * u.val x * modelDifferential E ℂ (H.factor (H.indexAt x) i) x v) := by
  have h₀ := H.mem_domain x
  have hF := (H.regular (H.indexAt x) i x ⟨h₀,hi⟩).contMDiffAt
    (((H.domain (H.indexAt x)).isOpen.inter (H.domain i).isOpen).mem_nhds ⟨h₀,hi⟩)
  have he := modelDifferential_pow_scaled hF n v
  have hp : (H.power n).factor ((H.power n).indexAt x) i =
      fun y ↦ H.factor (H.indexAt x) i y ^ n := by
    funext y
    simp [power]
  rw [modelDifferential_coeff u (show x ∈ (H.power n).domain i from hi),hp]
  linear_combination u.val x * he

end ComplexGeometry.LineCocycle
