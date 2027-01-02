module

import ComplexGeometry.Surface.Blowup.Canonical.Exceptional
import ComplexGeometry.Manifold.Extension.DiscreteHartogs
import ComplexGeometry.Manifold.Modification.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold

/-!
# Invariance of the canonical ring under a point blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
section Away
variable [T1Space X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Away from the center, blowdown is a biholomorphism onto the complement. -/
def awayDiffeomorph : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) (PointBlowup e a) X ∞ where
  toPartialEquiv := (away e a).toPartialEquiv
  open_source := (away e a).open_source
  open_target := (away e a).open_target
  contMDiffOn_toFun := (contMDiff_blowdown e a).contMDiffOn
  contMDiffOn_invFun := fun _ h ↦ (contMDiffAt_lift e a h).contMDiffWithinAt

theorem isLocalDiffeomorphAt_blowdown {p : PointBlowup e a} (hp : p.base ≠ a) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (blowdown e a) p :=
  (awayDiffeomorph e a).isLocalDiffeomorphAt _ _ _ hp

theorem isLocalDiffeomorphOn_lift :
    IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (lift e a) {a}ᶜ :=
  fun x ↦ (awayDiffeomorph e a).symm.isLocalDiffeomorphAt _ _ _ x.property

end Away

variable [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X]

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] in
include e in
theorem finrank_eq_two : Module.finrank ℂ E = 2 := by
  rw [e.toLinearEquiv.finrank_eq]
  simp [Module.finrank_prod]

omit [T2Space X] in
include e in
theorem codimension : HasCodimTwoCharts E {a} :=
  HasCodimTwoCharts.singleton (finrank_eq_two e).ge a

variable [FiniteDimensional ℂ E]

theorem pluricanonicalPullback_bijective (n : ℕ) :
    Bijective (pluricanonicalPullback (contMDiff_blowdown e a) n) :=
  (codimension e a).pluricanonicalPullback_bijective isClosed_singleton
    (contMDiff_blowdown e a) (isLocalDiffeomorphOn_lift e a)
    (fun _ _ ↦ rfl) (dense_image_lift e a) n

theorem canonicalRingPullback_bijective :
    Bijective (canonicalRingPullback (contMDiff_blowdown e a)) :=
  (codimension e a).canonicalRingPullback_bijective isClosed_singleton
    (contMDiff_blowdown e a) (isLocalDiffeomorphOn_lift e a)
    (fun _ _ ↦ rfl) (dense_image_lift e a)

theorem plurigenus_eq (n : ℕ) :
    plurigenus E (PointBlowup e a) n = plurigenus E X n :=
  (codimension e a).plurigenus_eq isClosed_singleton (contMDiff_blowdown e a)
    (isLocalDiffeomorphOn_lift e a) (fun _ _ ↦ rfl) (dense_image_lift e a) n

theorem kodairaDimension_eq :
    kodairaDimension E (PointBlowup e a) = kodairaDimension E X :=
  (codimension e a).kodairaDimension_eq isClosed_singleton (contMDiff_blowdown e a)
    (isLocalDiffeomorphOn_lift e a) (fun _ _ ↦ rfl) (dense_image_lift e a)

end PointBlowup

end ComplexGeometry
