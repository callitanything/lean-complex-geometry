module

import ComplexGeometry.Torus.MapLift
public import ComplexGeometry.Torus.Albanese.Basic
import ComplexGeometry.Torus.Affine
import ComplexGeometry.Algebra.Affine.UniqueAffine
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# The Albanese property of the identity of a compact complex torus
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem isAlbaneseMap_torus_id :
    IsAlbaneseMap.{v} E (id : AddAction.orbitRel.Quotient L E → _) := by
  refine ⟨inferInstance, contMDiff_id, ?_⟩
  intro F _ _ _ K _ _ f hf
  obtain ⟨A, b, hA, hfb⟩ := exists_affine_torus_lift L K hf
  obtain ⟨q, hq, _, _, hqb⟩ := exists_torus_affine L K A hA b
  have hfac : ∀ x, f x = q x + translationProjection K b := by
    intro x
    obtain ⟨y, rfl⟩ := (show Surjective (translationProjection L) from Quotient.mk_surjective) x
    exact (hfb y).trans (hqb y).symm
  refine ⟨⟨q, translationProjection K b⟩, ⟨hq, hfac⟩, ?_⟩
  intro c hc
  apply eq_affine_of_surjective (p := id) Function.surjective_id
  intro x
  exact (hc.2 x).symm.trans (hfac x)

end ComplexGeometry
