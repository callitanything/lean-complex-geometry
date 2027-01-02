module

import ComplexGeometry.Surface.Intersection.Local.IntersectionBranch
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity

/-!
# A repeated smooth factor contributes its multiplicity times the order
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
namespace LineCocycle

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B] {i : B → M} {b : B}
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T1Space M]
  {ν : Type*} {A : LineCocycle E M ν} {w : A.sections} {x : M} {m : ℕ}

theorem localIntersection_of_power_germ (d : 2 ≤ finrank ℂ E)
    (h : IsolatedCommonZeroAt s t x)
    (hw : ∃ v : holomorphicGerms E x, IsUnit v ∧ sectionGerm w x = sectionGerm s x ^ m * v) :
    localIntersection w t x = m * localIntersection s t x := by
  rw [← sectionGerm_powSection] at hw
  rw [localIntersection_comm, localIntersection_eq_of_unit t hw,
    localIntersection_pow_right d h.symm,localIntersection_comm]

theorem IsDefiningSection.localIntersection_of_power_germ
    [IsManifold 𝓘(ℂ) ∞ B] (hs : IsDefiningSection s (range i))
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsEmbedding i)
    (hd : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b)) (h : IsolatedCommonZeroAt s t (i b))
    (hw : ∃ v : holomorphicGerms E (i b), IsUnit v ∧
      sectionGerm w (i b) = sectionGerm s (i b) ^ m * v) :
    localIntersection w t (i b) =
      m * ((K.pullback hi).vanishingOrder (K.pullbackSections hi t) b).toNat := by
  have d : 2 ≤ finrank ℂ E := by rw [e.finrank_eq]; simp [finrank_prod]
  rw [LineCocycle.localIntersection_of_power_germ d h hw,
    hs.localIntersection_eq_vanishingOrder hi he hd h]

end LineCocycle

end ComplexGeometry
