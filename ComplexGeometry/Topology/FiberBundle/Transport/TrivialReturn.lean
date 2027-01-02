module

import ComplexGeometry.Topology.FiberBundle.Transport.CommonMultiple
public import ComplexGeometry.Topology.FiberBundle.Transport.ReturnHomotopy

/-!
# Comparing pullbacks to the original fiber at repeated periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open RationalCohomology

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace F]
  {p : X → B} {u : ℂ → B} (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  [T2Space X] [CompactSpace F]
  (he : Continuous fun z : ℂ × F ↦ (e z.1 z.2).val)

omit [T2Space X] [CompactSpace F] in
theorem pullback_return_eq_of_trivial {n : ℕ} {w : translationPeriods u}
    (h : pullback (markingReturn e w).toContinuousMap n = LinearMap.id)
    (g : C(F, ↥(p ⁻¹' {u 0}))) (hg : ∀ x, (g x).val = (e w.val x).val) :
    pullback g n = pullback (e 0).toContinuousMap n := by
  have heq : g = (e 0).toContinuousMap.comp (markingReturn e w).toContinuousMap := by
    ext x
    exact (hg x).trans (changeMarking_apply _ _ _ x).symm
  rw [heq, ← pullback_comp, h]
  rfl

include he in
theorem exists_multiple_pullback_return (n : ℕ)
    (hf : (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap n).Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ w : ℂ, Periodic u w →
      ∀ g : C(F, ↥(p ⁻¹' {u 0})), (∀ x, (g x).val = (e (m * w) x).val) →
        pullback g n = pullback (e 0).toContinuousMap n := by
  obtain ⟨m,hm,h⟩ := exists_nsmul_markingReturn e he n hf
  refine ⟨m,hm,fun w hw g hg ↦ ?_⟩
  apply pullback_return_eq_of_trivial e (h ⟨w,hw⟩) g
  intro x
  change (g x).val = (e (m • w) x).val
  rw [nsmul_eq_mul]
  exact hg x

end ComplexGeometry
