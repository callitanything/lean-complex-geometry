module

public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Divisor.DefiningSection.Basic

/-!
# The geometric multiplicity of a nonempty reduced divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections} {S : Set X}

theorem LineCocycle.IsDefiningSection.isReduced {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hs : IsDefiningSection s S) (e : E ≃ₗ[ℂ] F × ℂ) : L.IsReducedSection s S := by
  intro j x hx
  have h := hs.equation hx
  refine ⟨h.regular,h.frequently_ne_zero,h.eq_zero.mono fun _ he ↦ he.symm,?_⟩
  intro g hg hz
  obtain ⟨u,hu,he⟩ := h.divides e hg hz
  exact ⟨u,hu,he.mono fun y hy ↦ hy.trans (mul_comm _ _)⟩

theorem LineCocycle.IsCompactDivisor.multiplicity_of_reduced (D : IsCompactDivisor s)
    [Fintype ↥(divisorComponents s)] (hr : L.IsReducedSection s S) (hn : S.Nonempty) :
    D.multiplicity = 1 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨j,_⟩ := D.exists_component ((hr.eq_zero_iff x).mpr hx)
  exact Nat.dvd_one.mp (by rw [← D.weight_of_reduced j hr]; exact
    ⟨_,(D.multiplicity_mul_primitiveWeight j).symm⟩)

end ComplexGeometry
