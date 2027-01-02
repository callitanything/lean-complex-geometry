module

public import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
public import ComplexGeometry.Surface.MinimalModel.Basic
import ComplexGeometry.Manifold.Modification.FiniteCenterCanonical
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Invariants preserved by the map to a minimal model

All isomorphisms on pluricanonical sections use the pullback of the actual
projection. The target is not required to come with any choice of center.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

universe w

namespace MinimalModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type w}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]

variable (M : MinimalModel E X)

include M in
/-- The dimension of the model space, also available as `M.minimal.dimension`. -/
theorem finrank : Module.finrank ℂ E = 2 := M.minimal.dimension

theorem minimal_iff_steps_eq_zero : IsMinimalSurface E X ↔ M.steps = 0 := by
  refine ⟨M.sequence.length_eq_zero_of_minimal,fun h ↦ ?_⟩
  obtain ⟨φ,_⟩ := (show IsBlowdownSequence E 0 M.projection from h ▸ M.sequence).exists_equiv_of_zero
  let := Module.finite_of_finrank_pos (R := ℂ) (M := E) (by rw [M.finrank]; decide)
  exact ⟨inferInstance,M.finrank,fun i C ↦ M.minimal.no_exceptional _
    (C.comp_equiv M.finrank φ)⟩

theorem exists_partialDiffeomorph :
    ∃ (S : Set M.Space) (D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) X M.Space ∞),
      S.Finite ∧ (D : X → M.Space) = M.projection ∧ D.source = M.projection ⁻¹' Sᶜ ∧
      D.target = Sᶜ ∧ Dense D.source :=
  M.isModificationOffFinite.exists_partialDiffeomorph

variable [FiniteDimensional ℂ E]

theorem pluricanonicalPullback_bijective (n : ℕ) :
    Bijective (pluricanonicalPullback M.holomorphic n) :=
  M.isModificationOffFinite.pluricanonicalPullback_bijective M.finrank.ge n

theorem canonicalRingPullback_bijective :
    Bijective (canonicalRingPullback M.holomorphic) :=
  M.isModificationOffFinite.canonicalRingPullback_bijective M.finrank.ge

theorem plurigenus_eq (n : ℕ) :
    plurigenus E X n = plurigenus E M.Space n :=
  M.isModificationOffFinite.plurigenus_eq M.finrank.ge n

theorem kodairaDimension_eq :
    kodairaDimension E X = kodairaDimension E M.Space :=
  M.isModificationOffFinite.kodairaDimension_eq M.finrank.ge

@[expose] def canonicalPowerEquiv (n : ℕ) :
    canonicalPower E M.Space (n : ℤ) ≃ₗ[ℂ] canonicalPower E X (n : ℤ) :=
  LinearEquiv.ofBijective _ (M.pluricanonicalPullback_bijective n)

@[expose] def canonicalRingEquiv : canonicalRing E M.Space ≃ₐ[ℂ] canonicalRing E X :=
  AlgEquiv.ofBijective _ M.canonicalRingPullback_bijective

@[simp] theorem canonicalRingEquiv_term (n : ℕ) (s : canonicalPower E M.Space (n : ℤ)) :
    M.canonicalRingEquiv (canonicalTerm n s) = canonicalTerm n (M.canonicalPowerEquiv n s) :=
  canonicalRingPullback_term M.holomorphic n s

@[simp] theorem canonicalRingEquiv_symm_term (n : ℕ) (s : canonicalPower E X (n : ℤ)) :
    M.canonicalRingEquiv.symm (canonicalTerm n s) =
      canonicalTerm n ((M.canonicalPowerEquiv n).symm s) := by
  apply M.canonicalRingEquiv.injective
  rw [AlgEquiv.apply_symm_apply,M.canonicalRingEquiv_term,LinearEquiv.apply_symm_apply]

end MinimalModel

end ComplexGeometry
