module

import ComplexGeometry.Surface.Exceptional.Coordinates.SphereCovectors
import ComplexGeometry.Divisor.NormalBundle.NormalChart
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# Local tangent and normal frames in a fixed ambient chart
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
variable (P : NormalProjection E i (hyperplane.power (-1)))
variable [FiniteDimensional ℂ E]

/-- Tangent vector in the two fixed charts centered at a and i a. -/
def tangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    (i : RiemannSphere → X) (a x : RiemannSphere) : E :=
  chartDifferential ℂ E i a x 1

def normal (a x : RiemannSphere) : E →L[ℂ] ℂ :=
  (normalChart (hyperplane.power (-1)) i P.project a x).toContinuousLinearMap

theorem normal_tangent (ha : x ∈ (chartAt ℂ a).source)
    (hi : i x ∈ (chartAt E (i a)).source) :
    normal P a x (tangent E i a x) = 0 :=
  DFunLike.congr_fun (P.normalChart_comp ha hi) 1

/-- A local right inverse of the quotient and a left inverse of the tangent
parameter are obtained by rescaling two constant choices. -/
structure Frame (a : RiemannSphere) where
  vector : E
  read : E →L[ℂ] ℂ
  normal_ne : normal P a a vector ≠ 0
  tangent_ne : read (tangent E i a a) ≠ 0

theorem exists_frame (e : E ≃L[ℂ] ℂ × ℂ) (C : IsEmbeddedRationalCurve E i)
    (a : RiemannSphere) : Nonempty (Frame P a) := by
  have hm := mem_chart_source E (i a)
  have hc := mem_chart_source ℂ a
  have he : tangent E i a a ≠ 0 := by
    intro ht
    exact one_ne_zero ((injective_chartDifferential C.immersion hc hm)
      (ht.trans (map_zero _).symm))
  obtain ⟨L,hL⟩ := pick_covector e he
  obtain ⟨v,hv⟩ := P.chart_surjective hm ((hyperplane.power (-1)).mem_domain a) 1
  exact ⟨⟨v,L,fun h ↦ one_ne_zero (hv.symm.trans h),hL⟩⟩

namespace Frame

variable {P} (F : Frame P a)

def along (x : RiemannSphere) : E →L[ℂ] ℂ :=
  (F.read (tangent E i a x))⁻¹ • F.read

def lift (x : RiemannSphere) : E := (normal P a x F.vector)⁻¹ • F.vector

theorem along_tangent (hx : F.read (tangent E i a x) ≠ 0) :
    F.along x (tangent E i a x) = 1 := inv_mul_cancel₀ hx

theorem normal_lift (hx : normal P a x F.vector ≠ 0) :
    normal P a x (F.lift x) = 1 := by
  rw [lift,map_smul,smul_eq_mul,inv_mul_cancel₀ hx]

theorem regular_lift :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ F.lift a :=
  ((P.regular a F.vector).inv₀ F.normal_ne).smul contMDiffAt_const

theorem regular_along (C : IsEmbeddedRationalCurve E i) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ F.along a := by
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (tangent E i a) a :=
    contMDiffAt_chartDifferential (C.holomorphic a) 1
  exact ((F.read.contMDiffAt.comp a h).inv₀ F.tangent_ne).smul contMDiffAt_const

end Frame

theorem regular_normal (e : E ≃L[ℂ] ℂ × ℂ) (a : RiemannSphere) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (normal P a) a :=
  regular_covector e (P.regular a)

end ExceptionalNeighborhood

end ComplexGeometry
