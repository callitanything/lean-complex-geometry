module

import ComplexGeometry.Curve.Degree.SimpleZerosDegree
public import ComplexGeometry.Curve.Sphere.LineBundle.Point
import ComplexGeometry.LineBundle.Morphism.CompositionDifferential
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
public import ComplexGeometry.Curve.Degree.Basic
import ComplexGeometry.Curve.Degree.DegreeOneZero
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A degree one map to the sphere is biholomorphic
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {f : B → RiemannSphere} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f)
  (hd : (hyperplane.pullback hf).degree = 1)

include hd

theorem surjective_of_degree_one : Surjective f := by
  intro z
  by_contra hn
  have h : (hyperplane.pullback hf).IsTrivial := by
    refine ⟨hyperplane.pullbackSections hf (pointSection z), fun x ↦ ?_⟩
    rw [pullbackSections_apply,pointSection_ne_zero_iff]
    exact fun hx ↦ hn ⟨x,hx⟩
  exact zero_ne_one (h.degree_eq_zero.symm.trans hd)

theorem isPointSection_pullback_of_degree_one (x : B) :
    IsPointSection (hyperplane.pullbackSections hf (pointSection (f x))) x := by
  refine isPointSection_of_degree_one hd ?_ (pointSection_isPointSection (f x)).at_point
  obtain ⟨z,hz⟩ := exists_ne (f x)
  obtain ⟨y,rfl⟩ := surjective_of_degree_one hf hd z
  intro h
  exact (pointSection_ne_zero_iff (f x) (f y)).mpr hz (congrFun (congrArg Subtype.val h) y)

theorem bijective_of_degree_one : Bijective f := by
  refine ⟨fun x y he ↦ ?_,surjective_of_degree_one hf hd⟩
  by_contra hn
  have h := (isPointSection_pullback_of_degree_one hf hd y).away x hn
  rw [pullbackSections_apply,pointSection_ne_zero_iff] at h
  exact h he

theorem injective_mfderiv_of_degree_one (x : B) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x) := by
  have h := (isPointSection_pullback_of_degree_one hf hd x).differential_ne_zero
  rw [sectionDifferential_pullback] at h
  change Injective (modelDifferential ℂ ℂ f x)
  rw [LinearMap.injective_iff_surjective,LinearMap.surjective_iff_ne_zero]
  intro he
  exact h (by rw [he,LinearMap.zero_apply,map_zero])

theorem isLocalDiffeomorph_of_degree_one :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ f :=
  isLocalDiffeomorph_of_injective_mfderiv hf
    (injective_mfderiv_of_degree_one hf hd)

end ComplexGeometry.RiemannSphere
