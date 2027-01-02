module

public import ComplexGeometry.Algebra.Homological.Boundary.DerivedBoundary
public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveSequence
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# A common presentation of the first direct image on the entire base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace StructureResolution

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X]

local notation "OX" => SheafOfModules.unit (holomorphicStructureSheaf E X)

/-- The first injective sheaf in the chosen presentation of the structure module. -/
abbrev middle := CategoryTheory.Injective.under OX

abbrev inclusion : OX ⟶ middle E X := CategoryTheory.Injective.ι OX

abbrev quotient := cokernel (inclusion E X)

abbrev projection : middle E X ⟶ quotient E X := cokernel.π (inclusion E X)

theorem exact :
    (ShortComplex.mk (inclusion E X) (projection E X) (cokernel.condition _)).Exact :=
  (shortExact_injectiveSequence OX).exact

variable {E X} {Y : Type} [TopologicalSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)

attribute [local instance] preservesFiniteLimits_holomorphicPushforward

def boundary : (holomorphicPushforward hp).obj (quotient E X) ⟶ holomorphicFirstDirectImage hp :=
  rightDerivedBoundary (shortExact_injectiveSequence OX) (holomorphicPushforward hp)

theorem epi_boundary : Epi (boundary hp) := by
  have := injective_injectiveSequence OX
  exact epi_rightDerivedBoundary_of_isZero (shortExact_injectiveSequence OX)
    (holomorphicPushforward hp) ((holomorphicPushforward hp).isZero_rightDerived_obj_injective_succ 0 _)

theorem lift {V : Opens Y} {y : Y} (hy : y ∈ V) (r : Sec (holomorphicFirstDirectImage hp) V) :
    ∃ (U : Opens Y) (i : U ≤ V), y ∈ U ∧
      ∃ t : Sec (quotient E X) (fiberTube hp.continuous U),
        action (boundary hp) U t = rst (holomorphicFirstDirectImage hp) i r :=
  epi_lifts (boundary hp) (epi_boundary hp) V r y hy

end StructureResolution

end ComplexGeometry
