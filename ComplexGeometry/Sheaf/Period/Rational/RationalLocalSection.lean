module

import ComplexGeometry.Sheaf.Period.Rational.RationalParallel
import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductCohomology
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
public import ComplexGeometry.Sheaf.Period.Rational.RationalValue
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Local realization of a parallel family in the derived direct image
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (J : InjectiveResolution (GX (TopCat.of X) ℚ))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext
attribute [local instance] paracompact_open

theorem exists_local_section_parallel (h : HasProductBasis p U)
    (c : parallelFiberClasses p U 1) (b : U) :
    ∃ (W : Opens B) (e : W ≤ U), b.val ∈ W ∧
      ∃ s : S (constantImage p ℚ 1).obj W,
        ∀ a : W, rationalValue p J a s = c.val ⟨a.val, e a.property⟩ := by
  classical
  unfold HasProductBasis at h
  obtain ⟨W, e, hb, hcontract, ⟨t⟩⟩ := h (show U ≤ U from le_rfl) b
  let : ContractibleSpace ↥W := hcontract
  let a : W := ⟨b.val, hb⟩
  obtain ⟨α, hα⟩ := (t.bijective_pullback_inclusionInTube a 1).surjective (c.val b)
  obtain ⟨z, hz⟩ := surjective_rationalOpenClass J
    (locallyContractible_open (Opens.comap p W)) α
  let s := project p J W z
  let c' : parallelFiberClasses p W 1 :=
    ⟨fun x ↦ c.val ⟨x.val, e x.property⟩, mem_parallelFiberClasses_restrict e c⟩
  let d := rationalFiberValues p J W s
  have hv : evaluateFiber p a 1 d = evaluateFiber p a 1 c' := by
    change rationalValue p J a (project p J W z) = c.val b
    rw [rationalValue_project]
    change RationalCohomology.pullback (inclusionInTube p a) 1
      (rationalOpenClass J (locallyContractible_open (Opens.comap p W)) z) = c.val b
    rw [hz, hα]
  have hd : d = c' := t.injective_evaluateFiber a 1 hv
  refine ⟨W, e, hb, s, ?_⟩
  intro x
  exact congrArg (fun q : parallelFiberClasses p W 1 ↦ q.val x) hd

end DirectImage

end ComplexGeometry
