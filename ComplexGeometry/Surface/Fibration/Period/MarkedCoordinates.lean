module

public import ComplexGeometry.Topology.FiberBundle.Transport.ChangeMarking
public import ComplexGeometry.Algebra.Period.BasisAction
public import ComplexGeometry.Sheaf.Period.Variation.FiberRelations
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence

/-!
# Transforming period relations between two markings of one regular fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module RationalCohomology PeriodKernel

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (a : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {F I : Type} [TopologicalSpace F] [Fintype I]
  (e : F ≃ₜ ↥(p ⁻¹' {b})) (x : Basis I ℚ (RationalCohomology F 1))

/-- The columns of the pullback transport the relations from the
target marking to those of the source marking. -/
theorem mem_fiberPeriodRelations_changeMarking {c : B}
    (hd' : ∀ y, p y = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y))
    (d : F ≃ₜ ↥(p ⁻¹' {c})) (h : b = c) {z : I → ℂ}
    (hz : z ∈ fiberPeriodRelations hp hpr a c hd' d x) :
    transform (columns x (pullback (changeMarking e d h).toContinuousMap 1)) z ∈
      fiberPeriodRelations hp hpr a b hd e x := by
  subst c
  let A := regularFiberAtlas a hp b hd
  let := A.chartedSpace
  let Y := ↥(p ⁻¹' {b})
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  let P := (rationalToHolomorphic ℂ Y 1).comp (pullback e.symm.toContinuousMap 1)
  let f := pullback (changeMarking e d rfl).toContinuousMap 1
  change (∑ i, transform (columns x f) z i • P (x i)) = 0
  rw [transform_relation]
  have he (v : RationalCohomology F 1) :
      P (f v) = rationalToHolomorphic ℂ Y 1 (pullback d.symm.toContinuousMap 1 v) :=
    congrArg (rationalToHolomorphic ℂ Y 1) (pullback_changeMarking e d rfl v)
  simp_rw [he]
  exact hz

end ComplexGeometry
