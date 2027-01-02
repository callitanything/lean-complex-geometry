module

import ComplexGeometry.Surface.Exceptional.Normal.NormalRayDerivative
import ComplexGeometry.Surface.Exceptional.Coordinates.NormalSpan
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressions
import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import ComplexGeometry.Surface.Exceptional.Normal.NormalExpressionRegular

/-!
# The differential covers both the tangent line and the normal quotient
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

theorem tangent_image (hp : x ∈ T.patch p) (w : ℂ) :
    ∃ v : E, modelDifferential E E (S.expression e p) (exceptional e (0 : E) x) v =
      preferredToChart (T.good hp).ambient (modelDifferential ℂ E i x w) := by
  have he := h.regular_expression e (exceptional_mem_tube e h.pos x) (p := p) hp
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (T.chart p) (i x) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) (T.good hp).ambient
  have ht : S.expression e p ∘ exceptional e (0 : E) = T.chart p ∘ i :=
    funext (S.expression_exceptional e p)
  have hd := mfderiv_comp x (he.mdifferentiableAt (by simp))
    ((contMDiff_exceptional e (0 : E) x).mdifferentiableAt (by simp))
  rw [ht,mfderiv_comp x (hc.mdifferentiableAt (by simp))
    ((S.embedded.holomorphic x).mdifferentiableAt (by simp))] at hd
  change (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E (i p.val)) (i x)).comp _ = _ at hd
  rw [mfderiv_chartAt_eq_tangentCoordChange (T.good hp).ambient] at hd
  exact ⟨modelDifferential ℂ E (exceptional e (0 : E)) x w,DFunLike.congr_fun hd.symm w⟩

theorem transverse_image (hp : x ∈ T.patch p) :
    ∃ v : E, P.project x ((preferredToChart (T.good hp).ambient).symm
      (modelDifferential E E (S.expression e p) (exceptional e (0 : E) x) v)) = 1 := by
  have he : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (S.expression e p) (ray e x 0) := by
    rw [ray_zero]
    exact h.regular_expression e (exceptional_mem_tube e h.pos x) hp
  have hd := mfderiv_comp 0 (he.mdifferentiableAt (by simp))
    ((regular_ray e x 0).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have heq : fderiv ℂ (S.expression e p ∘ ray e x) 0 1 =
      modelDifferential E E (S.expression e p) (ray e x 0)
        (modelDifferential ℂ E (ray e x) 0 1) := DFunLike.congr_fun hd (1 : ℂ)
  rw [ray_zero] at heq
  refine ⟨modelDifferential ℂ E (ray e x) 0 1,?_⟩
  rw [← heq]
  exact S.normal_ray e hp

theorem injective_expression (hp : x ∈ T.patch p) :
    Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (S.expression e p) (exceptional e (0 : E) x)) :=
  injective_of_normal_image (modelDifferential E E _ _) (preferredToChart (T.good hp).ambient)
    (P.project x) (modelDifferential ℂ E i x) (P.ker x)
    (h.tangent_image e hp) (h.transverse_image e hp)

end Radius

end Atlas.Arcs

end ExceptionalNeighborhood

end ComplexGeometry
