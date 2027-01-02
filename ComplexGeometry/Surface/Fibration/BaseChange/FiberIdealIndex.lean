module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstBoundary
import ComplexGeometry.Surface.Fibration.Divisor.FiberGenus
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology

/-!
# The dimension of the cokernel and the obstruction to fiber restriction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)

open Module

variable [PreconnectedSpace X] (hpr : IsProperMap p)
  (hc : ∀ z, IsConnected (p ⁻¹' {z}))

/-- Cokernel over the center of the fiber, as a complex vector space. -/
abbrev fiberIdealFirstCokernel :=
  moduleStalk (holomorphicFirstDirectImage hp) b ⧸
    LinearMap.range (moduleStalkMap b (fiberIdealFirstMap hp b))

variable [T2Space X] (d : finrank ℂ E = 2)

include hpr hc d in
theorem finiteDimensional_fiberIdealFirstCokernel :
    FiniteDimensional ℂ (fiberIdealFirstCokernel hp b) ∧
    FiniteDimensional ℂ (LinearMap.ker (moduleStalkMap b (fiberIdealSecondMap hp b))) := by
  have D := isCompactDivisor_of_connected_fibers hp b hpr hc
  let : FiniteDimensional ℂ
      (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) :=
    D.finiteDimensional_cohomology d (LineCocycle.trivial E X) 1
  refine ⟨FiniteDimensional.of_injective _ (fiberIdealCokernelEquiv hp b hpr hc).injective,?_⟩
  rw [(exact_fiberFirstBoundary hp b hpr hc).linearMap_ker_eq]
  exact Module.Finite.range _

include hpr hc d in
theorem finrank_fiberIdealFirstCokernel_add_ker :
    finrank ℂ (fiberIdealFirstCokernel hp b) +
      finrank ℂ (LinearMap.ker (moduleStalkMap b (fiberIdealSecondMap hp b))) =
        finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) := by
  have D := isCompactDivisor_of_connected_fibers hp b hpr hc
  let : FiniteDimensional ℂ
      (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) :=
    D.finiteDimensional_cohomology d (LineCocycle.trivial E X) 1
  unfold fiberIdealFirstCokernel
  rw [(exact_fiberFirstBoundary hp b hpr hc).linearMap_ker_eq, Nat.add_comm,
    (fiberIdealCokernelEquiv hp b hpr hc).finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker (fiberFirstBoundary hp b hpr hc)

variable [CompactSpace X] [CompactSpace B] [ConnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hc in
theorem finrank_fiberIdealFirstCokernel_add_ker_eq_genus :
    finrank ℂ (fiberIdealFirstCokernel hp b) +
      finrank ℂ (LinearMap.ker (moduleStalkMap b (fiberIdealSecondMap hp b))) =
        (regularFiberAtlas e hp c hd).genus := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq, finrank_prod]; simp
  rw [finrank_fiberIdealFirstCokernel_add_ker hp b hp.continuous.isProperMap hc hdim]
  exact finrank_divisorStructure_fiber_eq_genus hp c hc e hd b

include hc in
theorem finrank_fiberIdealFirstCokernel_eq_genus_iff :
    finrank ℂ (fiberIdealFirstCokernel hp b) = (regularFiberAtlas e hp c hd).genus ↔
      Surjective (firstImageFiberRestriction hp b) := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq, finrank_prod]; simp
  have hproper := hp.continuous.isProperMap
  let := (finiteDimensional_fiberIdealFirstCokernel hp b hproper hc hdim).2
  rw [surjective_firstImageFiberRestriction_iff hp b hproper hc,
    ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := ℂ)]
  have he := finrank_fiberIdealFirstCokernel_add_ker_eq_genus hp b hc e c hd
  omega

include hc in
theorem finrank_fiberIdealFirstCokernel_of_genus_one
    (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    finrank ℂ (fiberIdealFirstCokernel hp b) ≤ 1 ∧
      (finrank ℂ (fiberIdealFirstCokernel hp b) = 1 ↔
        Surjective (firstImageFiberRestriction hp b)) := by
  have he := finrank_fiberIdealFirstCokernel_add_ker_eq_genus hp b hc e c hd
  have hi := finrank_fiberIdealFirstCokernel_eq_genus_iff hp b hc e c hd
  rw [hg] at he hi
  exact ⟨by omega,hi⟩

end ComplexGeometry
