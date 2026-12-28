module

public import ComplexGeometry.Manifold.Immersion.ImmersionSlice
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The local form of an embedded complex submanifold

A linear identification of the ambient model with a product fixes the
normal coordinates, independently of the complement used for the immersion.
-/

public section

open Function Filter Set Manifold Module IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {F D E X M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] {i : X → M} {a : X}

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × D)

include e in
theorem isHolomorphicSliceAt_of_isImmersionAt (hi : Topology.IsEmbedding i)
    (h : IsImmersionAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i a) :
    IsHolomorphicSliceAt F D E (range i) (i a) := by
  let G := h.complement
  have h : IsImmersionAtOfComplement G 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i a :=
    h.isImmersionAtOfComplement_complement
  let := FiniteDimensional.of_injective
    (h.equiv.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℂ F G))
    (h.equiv.injective.comp LinearMap.inr_injective)
  have hd := h.equiv.toLinearEquiv.finrank_eq.trans e.finrank_eq
  rw [finrank_prod,finrank_prod] at hd
  let m := LinearEquiv.ofFinrankEq (R := ℂ) G D (Nat.add_left_cancel hd)
  exact isHolomorphicSliceAt_of_isImmersionAtOfComplement
    (h.trans_F m.toContinuousLinearEquiv) hi

variable [IsManifold 𝓘(ℂ,F) ∞ X] [IsManifold 𝓘(ℂ,E) ∞ M]

include e in
theorem isHolomorphicSliceAt_of_embedding (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
    (hemb : Topology.IsEmbedding i) (hinj : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i a)) :
    IsHolomorphicSliceAt F D E (range i) (i a) :=
  isHolomorphicSliceAt_of_isImmersionAt e hemb
    ((hi.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ
      (mem_univ a) (by simp)).mpr hinj)

end ComplexGeometry
