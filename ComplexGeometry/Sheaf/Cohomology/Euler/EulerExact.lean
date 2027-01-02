module

import ComplexGeometry.Sheaf.Cohomology.Euler.EulerBoundary
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.CohomologyBound

/-!
# Additivity of the Euler characteristic for coherent analytic modules
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

theorem moduleEulerChar_add_of_shortExact (hS : S.ShortExact)
    (h₁ : IsCoherent S.X₁) (h₂ : IsCoherent S.X₂) (h₃ : IsCoherent S.X₃) :
    moduleEulerChar S.X₂ = moduleEulerChar S.X₁ + moduleEulerChar S.X₃ := by
  obtain ⟨n,h⟩ := exists_cohomology_bound E M
  have he := moduleEulerChar_partial_sum hS h₁.finiteDimensional_cohomology
    h₂.finiteDimensional_cohomology h₃.finiteDimensional_cohomology n
  have := h S.X₃ h₃ n le_rfl
  have hz : (moduleCohomologyδ hS n).range = ⊥ := by
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply]
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero] at he
  have H (A : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (hA : IsCoherent A) :=
    moduleEulerChar_eq_sum (n := n + 1) (A := A)
      (fun q hq ↦ h A hA q (le_trans (Nat.le_succ n) hq))
  rw [← H _ h₁,← H _ h₂,← H _ h₃] at he
  omega

end ComplexGeometry
