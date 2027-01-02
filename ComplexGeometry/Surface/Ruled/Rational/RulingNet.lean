module

import ComplexGeometry.Surface.Ruled.Rational.ResolvePair
import ComplexGeometry.Surface.Ruled.Rational.RulingPair
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# A generated net of square one above a ruling of genus zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

theorem IsHolomorphicFiberBundle.exists_triple_of_genus_zero
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) (hg : curveGenus B = 0)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : ConnectedSpace Z) (π : Z → X), IsModificationOffFinite E π ∧
      ∃ (μ : Type) (H : LineCocycle E Z μ), H.intersectionNumber d H = 1 ∧
        ∃ b : Fin 3 → H.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 := by
  obtain ⟨F,v,w,hvw,h₀,A,s,t,h₁,hs,ht,hf⟩ :=
    h.exists_twisted_pair_of_genus_zero d ha hg hne
  let φ := (A.tensorComm F).toHomLine
  refine exists_triple_on_modification d hs ht hf
    (φ.sectionsEquiv v) (φ.sectionsEquiv w) ?_ ?_
  · intro x
    have hx : φ.hom.val x = 1 := by
      rw [show φ = (A.tensorComm F).toHomLine from rfl, Iso.toHomLine_apply]
      rfl
    simpa only [Iso.sectionsEquiv_apply, hx, one_mul] using hvw x
  · rw [intersectionNumber_tensor_left, intersectionNumber_tensor_right d F, h₀,h₁]
    omega

end ComplexGeometry
