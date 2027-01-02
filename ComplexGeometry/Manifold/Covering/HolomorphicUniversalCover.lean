module

import ComplexGeometry.Manifold.Covering.Basic
import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation
import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient

/-!
# Existence of a holomorphic universal covering

The charted space upstairs is constructed on the topological universal
cover. The projection is a local biholomorphism for this atlas.
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

theorem exists_holomorphic_universalCover
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    [ConnectedSpace X] [T2Space X] :
    ∃ (T : Type u) (_ : TopologicalSpace T) (_ : ChartedSpace E T)
      (_ : IsManifold 𝓘(ℂ,E) ∞ T) (p : T → X),
      T2Space T ∧ SimplyConnectedSpace T ∧ IsQuotientCoveringMap p (deck p) ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p := by
  obtain ⟨T,_,ht,_,p,hp⟩ := exists_universalCover_of_real_model E (X := X)
  let := liftAtlas E hp.isCoveringMap.isLocalHomeomorph
  exact ⟨T,inferInstance,inferInstance,isManifold_liftAtlas hp.isCoveringMap.isLocalHomeomorph,
    p,t2Space_of_coveringMap hp.isCoveringMap,ht,hp,
    isLocalDiffeomorph_liftAtlas hp.isCoveringMap.isLocalHomeomorph⟩

end ComplexGeometry
