module

public import ComplexGeometry.Surface.Exceptional.Normal.NormalRay
public import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressions
import ComplexGeometry.Divisor.NormalBundle.NormalChart
import ComplexGeometry.Surface.Exceptional.Coordinates.NormalInfinity

/-!
# The normal derivative is the prescribed generator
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

theorem expression_ray_finite (S : T.Arcs) (p : ↥T.centers) (z : ℂ) :
    S.expression e p ∘ ray e (↑z : RiemannSphere) =
      fun t ↦ S.sol.value p z t + T.node p z := by
  funext t
  rw [comp_apply,S.expression_finite e p (ray_direction e _ t),ray_fst,output]

theorem expression_ray_infinity (S : T.Arcs) (p : ↥T.centers) :
    S.expression e p ∘ ray e infinity =
      fun t ↦ S.sol.inverseValue p 0 t + T.center p infinity := by
  funext t
  rw [comp_apply,expression,S.correction_inverse e p (by simp),ray_direction,
    atInfinity_infinity,ray_snd]

theorem projected_first_infinity [CompleteSpace E] (S : T.Arcs) (hp : infinity ∈ T.patch p) :
    P.project infinity ((preferredToChart (T.good hp).ambient).symm
      (fderiv ℂ (S.sol.inverseValue p 0) 0 1)) = 1 := by
  have h := S.first_infinity hp
  have he : (hyperplane.power (-1)).factor ((hyperplane.power (-1)).indexAt infinity)
      ((hyperplane.power (-1)).indexAt p.val) infinity = 1 := by
    rw [T.center_infinity hp]
    exact (hyperplane.power (-1)).self _ _ ((hyperplane.power (-1)).mem_domain infinity)
  change normalChart (hyperplane.power (-1)) i P.project p.val infinity
    (fderiv ℂ (S.sol.inverseValue p 0) 0 1) = 1 at h
  rw [P.chart_eq (T.good hp).ambient,he,one_smul] at h
  exact h

theorem normal_ray [CompleteSpace E] (S : T.Arcs) (hp : x ∈ T.patch p) :
    P.project x ((preferredToChart (T.good hp).ambient).symm
      (fderiv ℂ (S.expression e p ∘ ray e x) 0 1)) = 1 := by
  induction x using OnePoint.rec with
  | coe z =>
    rw [S.expression_ray_finite,fderiv_add_const,← (T.good hp).affineProject_eq]
    exact S.sol.first (i := p) (z := z) hp
  | infty =>
    rw [S.expression_ray_infinity,fderiv_add_const]
    exact S.projected_first_infinity hp

end Atlas.Arcs

end ExceptionalNeighborhood

end ComplexGeometry
