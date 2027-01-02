module

import ComplexGeometry.Sheaf.Fiber.Rank.FiberEvaluationSpan
import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberCoefficientLift
import ComplexGeometry.Topology.Cohomology.Rational.RationalSheafComparison
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# The span of the fiber values contains all rational periods
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))

variable {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}
  (hs : HolomorphicModule.IsFreeTuple s)

include hs

variable [T2Space M] (hpr : IsProperMap p)
  [ParacompactSpace ↥(p ⁻¹' {b})]

include hpr

set_option backward.isDefEq.respectTransparency false in
theorem rationalToHolomorphic_mem_fiberSpan (x : RationalCohomology ↥(p ⁻¹' {b}) 1) :
    rationalToHolomorphic F ↥(p ⁻¹' {b}) 1 x ∈
      Submodule.span ℂ (Set.range (fun i ↦
        (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s i))) := by
  let Y := ↥(p ⁻¹' {b})
  let y : fiberCohomology (⟨p, hp.continuous⟩ : C(M, B)) b ℚ :=
    (RationalCohomology.sheafEquiv (locallyContractible_of_real_model F Y) 1).symm x
  obtain ⟨V, hv, t, ht⟩ := exists_localSection_of_fiberCohomology hp b hi hpr
    (Rat.castHom ℂ).toAddMonoidHom y
  have hm := holomorphicFirstGerm_mem_span hp b hb hi hs hv t
  rw [ht] at hm
  exact hm

end ComplexGeometry
