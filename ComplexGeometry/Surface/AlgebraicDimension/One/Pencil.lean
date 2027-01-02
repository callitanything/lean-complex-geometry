module

import ComplexGeometry.LineBundle.Meromorphic.PencilMember
import ComplexGeometry.Surface.AlgebraicDimension.PencilBasePoints
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil

/-!
# Pencils on surfaces of algebraic dimension one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle RiemannSphere
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2)

include d

/-- A nonconstant meromorphic function on such a surface is the
quotient of two independent sections without base points. -/
theorem exists_independent_pencil_of_meromorphicFunction
    (ha : algebraicDimension E X ≤ 1) {F : meromorphicFunctions E X}
    (hF : ∀ c : ℂ, F ≠ algebraMap ℂ (meromorphicFunctions E X) c) :
    ∃ (A : LineCocycle E X X) (s t : A.sections) (ht : Dense {x | t.val x ≠ 0}),
      meromorphicQuotient s t ht = F ∧ commonZeros s t = ∅ ∧ t ≠ 0 ∧ ∀ c : ℂ, s ≠ c • t := by
  obtain ⟨A,s,t,ht,hf,h⟩ := exists_sections_without_commonZeros d ha F
  refine ⟨A,s,t,ht,hf,h,?_,fun c he ↦ hF c (hf.symm.trans ?_)⟩
  · obtain ⟨x,hx⟩ := ht.nonempty
    rintro rfl
    exact hx rfl
  exact (meromorphicQuotient_eq_constant_iff ht c).mpr he

theorem exists_independent_pencil_of_algebraicDimension_one (ha : algebraicDimension E X = 1) :
    ∃ (A : LineCocycle E X X) (s t : A.sections),
      commonZeros s t = ∅ ∧ t ≠ 0 ∧ ∀ c : ℂ, s ≠ c • t := by
  obtain ⟨F,hF⟩ := exists_nonconstant_meromorphicFunction E X (ha.trans_ne one_ne_zero)
  obtain ⟨A,s,t,_,_,h,ht,hn⟩ := exists_independent_pencil_of_meromorphicFunction d ha.le hF
  exact ⟨A,s,t,h,ht,hn⟩

theorem exists_sphere_map_of_algebraicDimension_one (ha : algebraicDimension E X = 1) :
    ∃ f : X → RiemannSphere, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f ∧ Surjective f := by
  obtain ⟨A,s,t,h,ht,hn⟩ := exists_independent_pencil_of_algebraicDimension_one d ha
  exact ⟨pencilMap s t h, contMDiff_pencilMap s t h, surjective_pencilMap s t h ht hn⟩

end ComplexGeometry
