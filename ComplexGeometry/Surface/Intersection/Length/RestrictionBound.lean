module

import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Divisor.Structure.DivisorModuleIso
public import ComplexGeometry.Surface.Intersection.Local.IntersectionStalk
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import ComplexGeometry.Sheaf.Support.DiscreteStalks
import ComplexGeometry.Surface.Intersection.Length.Euler
import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence

/-!
# Controlling the dimension of a restriction by a proper intersection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CategoryTheory

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
variable (d : finrank ℂ E = 2)

/-- The quotient has finite support and its global dimension includes
all local multiplicities. -/
theorem finrank_intersectionModule_eq
    (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite)
    {ν : Type*} (B : LineCocycle E M ν) :
    (finrank ℂ (moduleCohomology (intersectionModule s t B) 0) : ℤ) = L.intersectionNumber d K := by
  have h := hasDiscreteStalkSupport_of_finite hf
    (fun x hx ↦ subsingleton_intersectionStalk s t B x hx)
  rw [← h.moduleEulerChar_eq, moduleEulerChar_intersectionModule B hf,
    intersectionNumber_eq_sum_localIntersection d hs hf]

/-- The section of the restricted line is allowed to vanish at finitely
many points of the full divisor, including singular points. -/
theorem finrank_divisorModule_le_add_intersection
    (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite) :
    (finrank ℂ (moduleCohomology (divisorModule s K) 0) : ℤ) ≤
      finrank ℂ (moduleCohomology (divisorStructureModule s) 0) + L.intersectionNumber d K := by
  let S := intersectionSequence s t K
  have hS : S.ShortExact := shortExact_intersectionSequence K d.ge
    (fun x ↦ isolatedCommonZeroAt_of_finite x hf)
  let : FiniteDimensional ℂ (moduleCohomology S.X₁ 0) := finiteDimensional_divisorModule s (K.homLine K) 0
  let : FiniteDimensional ℂ (moduleCohomology S.X₂ 0) := finiteDimensional_divisorModule s K 0
  let : FiniteDimensional ℂ (moduleCohomology S.X₃ 0) :=
    (isCoherent_intersectionModule s t K).finiteDimensional_cohomology 0
  have h : finrank ℂ (moduleCohomology S.X₂ 0) ≤
      finrank ℂ (moduleCohomology S.X₁ 0) + finrank ℂ (moduleCohomology S.X₃ 0) := by
    have he := (moduleCohomologyMap 0 S.g).finrank_range_add_finrank_ker
    rw [(moduleCohomologyMap_exact hS 0).linearMap_ker_eq, add_comm] at he
    exact le_trans he.ge (add_le_add (LinearMap.finrank_range_le _) (Submodule.finrank_le _))
  rw [← finrank_intersectionModule_eq d hs hf K,
    ← (moduleCohomologyEquiv 0 (divisorModuleIsoOfLine s K.dualTensor)).finrank_eq]
  exact (Int.ofNat_le.mpr h).trans_eq (Int.natCast_add _ _)

end ComplexGeometry.LineCocycle
