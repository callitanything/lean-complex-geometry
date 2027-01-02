module

import ComplexGeometry.Surface.AlgebraicDimension.One.EllipticFactor
import ComplexGeometry.Surface.AlgebraicDimension.One.Pencil
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.LineBundle.Meromorphic.PencilMember
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Every compact complex surface of algebraic dimension one is elliptic
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 1)

open RiemannSphere
open scoped RiemannSphere

include d

/-- The construction can start with any nonconstant meromorphic function.
The finite map of curves recovers that same pencil, including its poles. -/
theorem exists_ellipticFibration_of_meromorphicFunction
    (hle : algebraicDimension E X ≤ 1) {f : meromorphicFunctions E X}
    (hf : ∀ c : ℂ, f ≠ algebraMap ℂ (meromorphicFunctions E X) c) :
    ∃ (A : LineCocycle E X X) (s t : A.sections) (ht : Dense {x | t.val x ≠ 0})
      (h : commonZeros s t = ∅), meromorphicQuotient s t ht = f ∧
      ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
        (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
        (p : X → B) (r : B → RiemannSphere), IsEllipticFibration E p ∧
        ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ p = pencilMap s t h ∧ Surjective r ∧
        IsProperMap r ∧ ∀ z, (r ⁻¹' {z}).Finite := by
  obtain ⟨A,s,t,ht,he,h,ht',hn⟩ := exists_independent_pencil_of_meromorphicFunction d hle hf
  exact ⟨A,s,t,ht,h,he,exists_elliptic_factor_of_algebraicDimension_le_one d hle
    (contMDiff_pencilMap s t h) (surjective_pencilMap s t h ht' hn)⟩

include ha

theorem exists_ellipticFibration_of_algebraicDimension_one :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsEllipticFibration E p := by
  obtain ⟨f,hf⟩ := exists_nonconstant_meromorphicFunction E X (ha.trans_ne one_ne_zero)
  obtain ⟨_,_,_,_,_,_,B,t,c,m,hT,hK,hC,hn,p,_,hp,_⟩ :=
    exists_ellipticFibration_of_meromorphicFunction d ha.le hf
  exact ⟨B,t,c,m,hT,hK,hC,hn,p,hp⟩

/-- BHPV VI.5.1. The fibration exists on the original surface. -/
theorem isEllipticSurface_of_algebraicDimension_one : IsEllipticSurface E X :=
  ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,
    exists_ellipticFibration_of_algebraicDimension_one d ha⟩

end ComplexGeometry
