module

import ComplexGeometry.LineBundle.Log.ScalingEndpoints
import ComplexGeometry.LineBundle.Cohomology.ProductEuler
import ComplexGeometry.LineBundle.Log.LogChern
import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.LineBundle.Tensor.Evaluation
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.LineBundle.Log.Basic
import ComplexGeometry.LineBundle.Chern.Operations

/-!
# Equality of the Euler characteristics of two lines with the same integral Chern class
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

attribute [local instance] productCharts isManifold_product

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}

theorem holomorphicEulerChar_tensor_logAtlas (L : LineCocycle E X ι) (u : K.LogAtlas) :
    (L.tensor K).holomorphicEulerChar = L.holomorphicEulerChar := by
  let D := (L.pullback (contMDiff_product_fst (D := ℂ) (B := ℂ))).tensor u.scaling
  have h := D.holomorphicEulerChar_product_eq (1 : ℂ) 0
  change (L.tensor (u.scaling.pullback (contMDiff_product_incl (1 : ℂ)))).holomorphicEulerChar =
    (L.tensor (u.scaling.pullback (contMDiff_product_incl (0 : ℂ)))).holomorphicEulerChar at h
  rw [((Iso.refl L).tensor u.scalingOneIso).holomorphicEulerChar_eq,
    ((Iso.refl L).tensor u.scalingZeroIso).holomorphicEulerChar_eq,
    L.tensorTrivial.holomorphicEulerChar_eq] at h
  exact h

/-- The classes in this comparison have integral coefficients. -/
theorem holomorphicEulerChar_eq_of_firstChern_eq (h : L.firstChern = K.firstChern) :
    L.holomorphicEulerChar = K.holomorphicEulerChar := by
  have hz : (L.homLine K).firstChern = 0 := by
    rw [firstChern_homLine, h, sub_self]
  obtain ⟨u⟩ := (L.homLine K).nonempty_logAtlas_iff_firstChern_eq_zero.mpr hz
  exact (holomorphicEulerChar_tensor_logAtlas L u).symm.trans
    (L.tensorHomIso K).holomorphicEulerChar_eq

theorem holomorphicEulerChar_eq_of_firstChern_eq_zero (h : L.firstChern = 0) :
    L.holomorphicEulerChar = structureEulerChar E X :=
  L.holomorphicEulerChar_eq_of_firstChern_eq (K := trivial E X)
    (h.trans (firstChern_trivial E X).symm)

end ComplexGeometry.LineCocycle
