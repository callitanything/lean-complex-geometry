module

import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressionDifferential
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
public import ComplexGeometry.Surface.Exceptional.Coordinates.NormalParametrization
import ComplexGeometry.Manifold.Derivative.LocalInverse
import ComplexGeometry.Surface.Blowup.PointBlowupManifold

/-!
# The map of the tube is locally biholomorphic along its zero section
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

open ProjectiveGrowth

namespace Atlas.Arcs

variable {T : Atlas P} {p q r : ↥T.centers} {S : T.Arcs} {ρ : ℝ} {t : ℂ}

open PointBlowup

variable (e : E ≃L[ℂ] ℂ × ℂ) {y : PointBlowup e (0 : E)}

variable [CompleteSpace E]

namespace Radius

variable (h : S.Radius ρ)

include h

theorem injective_parametrization (x : RiemannSphere) :
    Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (S.parametrization e) (exceptional e (0 : E) x)) := by
  obtain ⟨p,hp⟩ := T.cover x
  let y := exceptional e (0 : E) x
  have hy : y ∈ tube e ρ := exceptional_mem_tube e h.pos x
  have ht : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (T.chart p) (S.parametrization e y) := by
    dsimp [y]
    rw [S.parametrization_exceptional]
    exact isLocalDiffeomorphAt_chartAt (T.good hp).ambient
  have hh : Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (T.chart p ∘ S.parametrization e) y) := by
    rw [(h.chart_parametrization e hy (p := p) hp).mfderiv_eq]
    exact h.injective_expression e hp
  rw [mfderiv_comp y (ht.contMDiffAt.mdifferentiableAt (by simp))
    ((h.regular_parametrization e hy).mdifferentiableAt (by simp))] at hh
  exact fun _ _ he ↦ hh (congrArg (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E)
    (T.chart p) (S.parametrization e y)) he)

theorem local_parametrization (x : RiemannSphere) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (S.parametrization e) (exceptional e (0 : E) x) := by
  apply isLocalDiffeomorphAt_of_injective_mfderiv _ (h.injective_parametrization e x)
  filter_upwards [(tube_open e ρ).mem_nhds (exceptional_mem_tube e h.pos x)] with v hv
  exact h.regular_parametrization e hv

end Radius

end Atlas.Arcs

end ExceptionalNeighborhood

end ComplexGeometry
