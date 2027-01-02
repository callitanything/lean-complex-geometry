module

public import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressions
import ComplexGeometry.Analysis.Gluing.Arc.InverseArc
import ComplexGeometry.Surface.Exceptional.Coordinates.NormalInfinity

/-!
# Holomorphicity on the model tube including the reciprocal chart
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

theorem regular_correction_finite (hy : y ∈ tube e ρ) (hp : y.direction ∈ T.patch p)
    (hf : y.direction ∈ affine.source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (S.correction e p) y := by
  have hx : y.direction = ↑(affine y.direction) := (affine.left_inv hf).symm
  have hm : affine y.direction ∈ T.affineCover.U p := by
    change (↑(affine y.direction) : RiemannSphere) ∈ T.patch p
    rwa [← hx]
  have ha := S.sol.analytic_value hm (h.converges (small_finite e hx hy))
  have hd := plane_direction e y
  have hj := ((contMDiffAt_angle (c := false) hf).comp y hd).prodMk_space (plane_axis e false y)
  apply (ha.contDiffAt.contMDiffAt.comp_of_eq hj rfl).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.tendsto.eventually (affine.open_source.eventually_mem hf)]
    with v hv
  exact S.correction_affine e p hv

theorem regular_correction_inverse (hy : y ∈ tube e ρ) (hp : y.direction ∈ T.patch p)
    (hf : y.direction ∈ atInfinity.source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (S.correction e p) y := by
  have hm : atInfinity y.direction ∈ T.inversePatch p := by
    change atInfinity.symm (atInfinity y.direction) ∈ T.patch p
    rwa [atInfinity.left_inv hf]
  have ha := S.sol.analytic_inverseValue (T.open_inversePatch p) T.affine_of_inverse hm
    (h.converges (small_inverse e hf hy))
  have hd := plane_direction e y
  have hj := ((contMDiffAt_angle (c := true) hf).comp y hd).prodMk_space (plane_axis e true y)
  apply (ha.contDiffAt.contMDiffAt.comp_of_eq hj rfl).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.tendsto.eventually (atInfinity.open_source.eventually_mem hf)]
    with v hv
  exact S.correction_inverse e p hv

theorem regular_expression (hy : y ∈ tube e ρ) (hp : y.direction ∈ T.patch p) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (S.expression e p) y := by
  have hc := (T.regular_center S.embedded (subset_closure hp)).comp y (plane_direction e y)
  by_cases hf : y.direction = infinity
  · exact (h.regular_correction_inverse e hy hp (by simp [hf])).add hc
  · exact (h.regular_correction_finite e hy hp hf).add hc

end Radius

end Atlas.Arcs

end ExceptionalNeighborhood

end ComplexGeometry
