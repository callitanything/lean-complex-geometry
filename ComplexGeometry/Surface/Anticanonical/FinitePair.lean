module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Divisor.Component.PositiveDegreeOne

/-!
# Proper intersections over a pencil and its square
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections}

/-- The second equation avoids the base point of every member of the pencil. -/
theorem finite_commonZeros_with_square (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (c b : ℂ) : (commonZeros (t - c • s) (u - b • H.powSection s 2)).Finite := by
  have h₁ : t - c • s ≠ 0 := sub_ne_zero.mpr (hn c)
  have h₂ : (t - c • s).val a = 0 := by
    change t.val a - c * s.val a = 0
    rw [ha.1,ha.2,mul_zero,sub_zero]
  have h₃ : (u - b • H.powSection s 2).val a ≠ 0 := by
    change u.val a - b * s.val a ^ 2 ≠ 0
    simpa [ha.1] using hv
  obtain ⟨hr,hi⟩ := reduced_irreducible_of_degree_one hp (H.dense_nonzero h₁) hu
  apply ((IsCompactDivisor.of_dense hr.dense_nonzero).finite_commonZeros_iff d).mpr
  intro C
  have he : C.val = {x | (t - c • s).val x = 0} :=
    Subset.antisymm C.property.1.2 (C.property.2 ⟨hi,Subset.rfl⟩ C.property.1.2)
  exact ⟨a,he.symm ▸ h₂,h₃⟩

end ComplexGeometry.LineCocycle
