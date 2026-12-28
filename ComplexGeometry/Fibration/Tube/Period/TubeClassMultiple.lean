module

public import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafFamily
public import ComplexGeometry.Topology.Cohomology.Integral.IntegralValueMultiple
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge
public import ComplexGeometry.Sheaf.Period.Integral.IntegralParallel

/-!
# Simultaneous integral lifts when the classes on a tube have finite denominators
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable [ParacompactSpace ↥(Opens.comap p U)]
  (hU : LocallyContractibleSpace ↥(Opens.comap p U))
  (hF : ∀ b : V, LocallyContractibleSpace ↥(p ⁻¹' {b.val}))

include hU in
theorem exists_integralTubeClasses_of_rational
    [Module.Finite ℤ (FirstHomology (Opens.comap p U))]
    {ι : Type*} [Finite ι] (s : ι → integralFirstSections p V)
    (α : ι → RationalCohomology ↥(Opens.comap p U) 1)
    (hα : ∀ j (a : U) (ha : a.val ∈ V),
      RationalCohomology.pullback (inclusionInTube p a) 1 (α j) =
        rationalizedIntegralValue p hp hF ⟨a.val, ha⟩ (s j)) :
    ∃ (n : ℕ) (_ : 0 < n) (x : ι → integralTubeClasses p U),
      ∀ j (a : U) (ha : a.val ∈ V),
        BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p a)) ℤ 1 (x j) =
          n • integralFirstValue p hp a.val ha (s j) := by
  obtain ⟨n, hn, x, hx⟩ := RationalCohomology.exists_common_multiple_ofIntegralSheaf hU α
  refine ⟨n, hn, x, ?_⟩
  intro j a ha
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  let : ParacompactSpace ↥(p ⁻¹' {a.val}) := inferInstance
  exact RationalCohomology.pullConstant_eq_nsmul_of_pullback hU (hF ⟨a.val, ha⟩)
    (inclusionInTube p a) (hx j) (hα j a ha)

end ComplexGeometry
