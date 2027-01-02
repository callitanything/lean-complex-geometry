module

import ComplexGeometry.Surface.Exceptional.Coordinates.NormalLocalInverse
import ComplexGeometry.Manifold.Covering.Lift.CompactLocalInverse
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import ComplexGeometry.Surface.Exceptional.Basic

/-!
# The neighborhood of a rational curve with normal line of degree minus one

The surface is Hausdorff. The compact subset used in the inverse function
argument is the exceptional curve.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open PointBlowup

theorem exists_neighborhood [T2Space X] (e : E ≃L[ℂ] ℂ × ℂ)
    (C : IsExceptionalCurveOfFirstKind E i) :
    ∃ D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) (PointBlowup e (0 : E)) X ∞,
      ∀ x : RiemannSphere, exceptional e (0 : E) x ∈ D.source ∧
        D (exceptional e (0 : E) x) = i x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let : Nonempty (PointBlowup e (0 : E)) := ⟨exceptional e 0 infinity⟩
  obtain ⟨Q⟩ := C.normal
  obtain ⟨T⟩ := exists_atlas e C.toIsEmbeddedRationalCurve Q
  obtain ⟨S⟩ := T.exists_arcs C.toIsEmbeddedRationalCurve
  obtain ⟨ρ,hρ⟩ := S.exists_radius
  have hk : IsCompact (range (exceptional e (0 : E))) :=
    isCompact_range (continuous_exceptional e (0 : E))
  have hi : InjOn (S.parametrization e) (range (exceptional e (0 : E))) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    rw [S.parametrization_exceptional,S.parametrization_exceptional] at h
    exact congrArg _ (C.embedding.injective h)
  have hf : ∀ y ∈ range (exceptional e (0 : E)),
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (S.parametrization e) y := by
    rintro _ ⟨x,rfl⟩
    exact hρ.local_parametrization e x
  obtain ⟨D,hd,he⟩ := exists_partialDiffeomorph_of_compact hk hi hf
  refine ⟨D,fun x ↦ ⟨hd (mem_range_self _),?_⟩⟩
  rw [he,S.parametrization_exceptional]

end ExceptionalNeighborhood

end ComplexGeometry
