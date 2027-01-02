module

import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressionRegular
public import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressions
import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressionChart

/-!
# A holomorphic map from the model tube to the given surface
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

/-- The construction is global as a function. Its domain of regularity
contains the open tube supplied by the common bound. -/
def parametrization (S : T.Arcs) (y : PointBlowup e (0 : E)) : X :=
  let p := (T.cover y.direction).choose
  (T.chart p).symm (S.expression e p y)

@[simp] theorem parametrization_exceptional (S : T.Arcs) (x : RiemannSphere) :
    S.parametrization e (exceptional e (0 : E) x) = i x := by
  unfold parametrization
  dsimp only
  rw [S.expression_exceptional]
  exact (T.chart _).left_inv (T.good (T.cover x).choose_spec).ambient

variable [CompleteSpace E]

namespace Radius

variable (h : S.Radius ρ)

include h

theorem parametrization_eq (hy : y ∈ tube e ρ) (hp : y.direction ∈ T.patch p) :
    S.parametrization e y = (T.chart p).symm (S.expression e p y) :=
  h.agree e hy (T.cover y.direction).choose_spec hp

theorem eventually_parametrization_eq (hy : y ∈ tube e ρ) (hp : y.direction ∈ T.patch p) :
    S.parametrization e =ᶠ[𝓝 y] (T.chart p).symm ∘ S.expression e p := by
  filter_upwards [(tube_open e ρ).mem_nhds hy,(plane_direction e y).continuousAt.tendsto.eventually
    ((T.isOpen p).eventually_mem hp)] with v hv hv'
  exact h.parametrization_eq e hv hv'

theorem chart_parametrization (hy : y ∈ tube e ρ) (hp : y.direction ∈ T.patch p) :
    T.chart p ∘ S.parametrization e =ᶠ[𝓝 y] S.expression e p := by
  filter_upwards [(tube_open e ρ).mem_nhds hy,(plane_direction e y).continuousAt.tendsto.eventually
    ((T.isOpen p).eventually_mem hp)] with v hv hv'
  rw [comp_apply,h.parametrization_eq e hv hv',(T.chart p).right_inv (h.expression_mem e hv hv')]

theorem regular_parametrization (hy : y ∈ tube e ρ) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (S.parametrization e) y := by
  obtain ⟨p,hp⟩ := T.cover y.direction
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (T.chart p).symm (S.expression e p y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _) (h.expression_mem e hy hp)
  exact (hc.comp y (h.regular_expression e hy hp)).congr_of_eventuallyEq
    (h.eventually_parametrization_eq e hy hp)

end Radius

end Atlas.Arcs

end ExceptionalNeighborhood

end ComplexGeometry
