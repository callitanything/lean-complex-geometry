module

public import ComplexGeometry.Topology.FiberBundle.Transport.ReturnHomotopy
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph

/-!
# Rational monodromy over the translation periods of a parametrization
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

include he in
theorem homeomorphPullback_markingReturn_add (n : ℕ) (v w : translationPeriods u) :
    homeomorphPullback (markingReturn e (v+w)) n =
      homeomorphPullback (markingReturn e v) n * homeomorphPullback (markingReturn e w) n := by
  rw [add_comm]
  let g := changeMarking (e (w.val+v.val)) (e w.val) (v.property w.val)
  have h : markingReturn e (w+v) = g.trans (markingReturn e w) :=
    (changeMarking_trans _ _ _ _ _).symm
  have hh : pullback g.toContinuousMap n = pullback (markingReturn e v).toContinuousMap n :=
    pullback_eq_of_homotopic (markingReturn_homotopic e he w.val v) n
  rw [h]
  apply LinearEquiv.ext
  intro z
  change pullback ((markingReturn e w).toContinuousMap.comp g.toContinuousMap) n z =
    pullback (markingReturn e v).toContinuousMap n
      (pullback (markingReturn e w).toContinuousMap n z)
  rw [← pullback_comp_apply, hh]

include he in
/-- Translation periods act on the rational cohomology of the marked model. -/
def markingMonodromy (n : ℕ) :
    Multiplicative (translationPeriods u) →*
      (RationalCohomology F n ≃ₗ[ℚ] RationalCohomology F n) where
  toFun w := homeomorphPullback (markingReturn e w.toAdd) n
  map_one' := by
    change homeomorphPullback (changeMarking (e 0) (e 0) rfl) n = 1
    rw [changeMarking_self]
    apply LinearEquiv.ext
    intro z
    exact LinearMap.congr_fun (pullback_id F n) z
  map_mul' v w := homeomorphPullback_markingReturn_add e he n v.toAdd w.toAdd

end ComplexGeometry
