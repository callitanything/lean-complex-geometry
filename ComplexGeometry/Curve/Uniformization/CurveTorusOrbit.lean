module

import ComplexGeometry.Curve.Uniformization.CurveTrajectory
public import ComplexGeometry.Torus.TranslationProjection
import ComplexGeometry.Manifold.Quotient.CommonQuotient
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory

/-!
# Uniformization of a compact curve with a nonvanishing holomorphic vector field
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {V : B → ℂ}

/-- The point above the origin can be prescribed. The uniformizing map
is an integral curve of the given field in the original time coordinate. -/
theorem exists_torus_trajectory (hv : ∀ y, IsHolomorphicVectorFieldAt V y)
    (hn : ∀ y, V y ≠ 0) (b : B) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∃ e : AddAction.orbitRel.Quotient L ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B,
        e (translationProjection L 0) = b ∧ IsHolomorphicTrajectory V (e ∘ translationProjection L) := by
  obtain ⟨γ,h₀,hγ,hl,hs,⟨hd,hL⟩,he⟩ := exists_lattice_trajectory hv hn b
  let L := translationPeriods γ
  obtain ⟨e,h⟩ := exists_diffeomorph_of_same_fibers
    (isLocalDiffeomorph_translationProjection L) Quotient.mk_surjective hl hs
    (fun s t ↦ (translationProjection_eq_iff L).trans (he s t).symm)
  exact ⟨L,hd,hL,e,(congrFun h 0).trans h₀, h.symm ▸ hγ⟩

end ComplexGeometry
