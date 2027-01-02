module

import ComplexGeometry.Surface.Intersection.Cycle.SheetSum
import ComplexGeometry.Surface.Intersection.Local.IntersectionPullback
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Intersection numbers under local biholomorphisms with a constant number of sheets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable (d : finrank ℂ E = 2)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] {p : Y → M}

theorem intersectionNumber_pullback_of_finite_commonZeros (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n)
    {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
    {s : L.sections} {t : K.sections}
    (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite) :
    (L.pullback hp.contMDiff).intersectionNumber d (K.pullback hp.contMDiff) =
      (n : ℤ) * L.intersectionNumber d K := by
  have hs' : Dense {y | (L.pullbackSections hp.contMDiff s).val y ≠ 0} :=
    hs.preimage hp.isOpenMap
  have hf' : (commonZeros (L.pullbackSections hp.contMDiff s)
      (K.pullbackSections hp.contMDiff t)).Finite :=
    finite_preimage_of_card_fiber hf hn hc
  rw [intersectionNumber_eq_sum_commonZeros d hs' hf',intersectionNumber_eq_sum_commonZeros d hs hf,
    ← sum_preimage_of_card_fiber hf hn hc hf' (fun x ↦ (localIntersection s t x : ℤ))]
  exact Finset.sum_congr rfl fun y _ ↦ congrArg Nat.cast
    (localIntersection_pullback s t hp.contMDiff (hp y))

end ComplexGeometry.LineCocycle
