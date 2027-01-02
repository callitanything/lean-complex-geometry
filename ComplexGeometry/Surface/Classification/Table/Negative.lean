module

import ComplexGeometry.Manifold.Modification.FiniteCenterCanonical
import ComplexGeometry.Surface.Ruled.BaseBetti
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Surface.AlgebraicDimension.Two.SphereBundle
import ComplexGeometry.Surface.ProjectivePlane.CanonicalVanishing

/-!
# Rational surfaces and holomorphically ruled surfaces
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat RiemannSphere ProjectivePlane

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Bimeromorphic equivalence witnessed by a common smooth compact surface.
The two arrows start on the common surface. Each arrow is proper,
holomorphic and invertible away from a finite set in its target. -/
@[expose] def HasCommonModification (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y] : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
    (_ : IsManifold 𝓘(ℂ,E) ∞ Z) (_ : T2Space Z) (_ : CompactSpace Z) (_ : ConnectedSpace Z)
    (f : Z → X) (g : Z → Y), IsModificationOffFinite E f ∧ IsModificationOffFinite E g

/-- A rational surface, using a common modification with the projective
plane. The auxiliary copy of the plane uses the same model space as X. -/
@[expose] def IsRationalSurface : Prop :=
  IsCompactComplexSurface E X ∧
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y),
      HasCommonModification E X Y ∧ Nonempty (Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)

/-- A holomorphic projective line bundle over a compact connected curve
of genus g. The local product condition includes the projection. -/
@[expose] def IsRuledSurface (g : ℕ) : Prop :=
  IsCompactComplexSurface E X ∧
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), curveGenus B = g ∧ IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p

variable {E X} [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] in
theorem isRationalSurface_of_plane (d : finrank ℂ E = 2)
    (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) : IsRationalSurface E X :=
  ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,
    X,_,_,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨X,_,_,inferInstance,inferInstance,inferInstance,inferInstance,id,id,
      IsModificationOffFinite.id E X,IsModificationOffFinite.id E X⟩,⟨e⟩⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- A rational surface has Kodaira dimension minus infinity. Its surface structure supplies the manifold and finite-dimensional assumptions. -/
theorem IsRationalSurface.kodairaDimension_eq_bot (h : IsRationalSurface E X) :
    @kodairaDimension E X _ _ _ _ h.1.manifold = ⊥ := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ h.1.dimension
  let : IsManifold 𝓘(ℂ,E) ∞ X := h.1.manifold
  let : T2Space X := h.1.hausdorff
  obtain ⟨hX,Y,t,c,a,hT,hK,hC,⟨Z,t',c',a',ht,hk,hc,f,g,hf,hg⟩,⟨e⟩⟩ := h
  rw [← hf.kodairaDimension_eq hX.dimension.ge, hg.kodairaDimension_eq hX.dimension.ge]
  exact ProjectivePlane.kodairaDimension_eq_bot_of_plane e hX.dimension

theorem IsRuledSurface.kodairaDimension_eq_bot {g : ℕ} (h : IsRuledSurface E X g) :
    kodairaDimension E X = ⊥ := by
  obtain ⟨hX,B,t,c,a,hT,hK,hC,hN,p,_,hp⟩ := h
  exact hp.kodairaDimension_eq_bot_of_sphere hX.dimension

omit [ConnectedSpace X] in
theorem IsRuledSurface.firstBettiNumber_eq {g : ℕ} (h : IsRuledSurface E X g) :
    firstBettiNumber X = ((2 * g : ℕ) : ℕ∞) := by
  obtain ⟨_,B,t,c,a,hT,hK,hC,hN,p,rfl,hp⟩ := h
  exact hp.firstBettiNumber_eq_of_sphere.trans (firstBettiNumber_eq_two_mul_curveGenus B)

end ComplexGeometry
