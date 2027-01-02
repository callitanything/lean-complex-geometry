module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import ComplexGeometry.Torus.TranslationProjection

/-!
# The universal property of an Albanese map with an unpointed source
-/

@[expose] public noncomputable section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe v

variable {X : Type*} [TopologicalSpace X]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- The unpointed Albanese property. The target is a compact complex torus.
A map into any full lattice quotient factors uniquely as a holomorphic
homomorphism after the given map, followed by a translation. -/
def IsAlbaneseMap {B : Submodule ℤ G} [DiscreteTopology B]
    (p : X → AddAction.orbitRel.Quotient B G) : Prop :=
  IsZLattice ℝ B ∧ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, G) ∞ p ∧
  ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (K : Submodule ℤ F) [DiscreteTopology K] [IsZLattice ℝ K],
    letI : ProperSpace F := FiniteDimensional.proper ℂ F
    ∀ f : X → AddAction.orbitRel.Quotient K F, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
      ∃! a : (AddAction.orbitRel.Quotient B G →+ AddAction.orbitRel.Quotient K F) ×
          AddAction.orbitRel.Quotient K F,
        ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ a.1 ∧ ∀ x, f x = a.1 (p x) + a.2

end ComplexGeometry
