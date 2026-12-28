module

public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantFibre
public import ComplexGeometry.Sheaf.Cohomology.Compact.CompactConstant
public import ComplexGeometry.Fibration.Curve.PulledParameter

/-!
# Lifting a class on a compact fibre to a tubular neighbourhood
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
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable [T2Space X] (hp : IsProperMap p)

include hp

theorem exists_constantCycle (b : B) (x : fibreCohomology p b P) :
    ∃ (U : Opens B) (hb : b ∈ U) (z : S (firstCycles J).obj (Opens.comap p U)),
      constantCycle p J b hb z = x := by
  have hcompact : IsCompact (p ⁻¹' {b}) := hp.isCompact_preimage isCompact_singleton
  obtain ⟨V, hV, z, hz⟩ := exists_constantAlong hcompact J x
  obtain ⟨U, hb, _, hU⟩ := exists_fibreTube_le p.continuous hp.isClosedMap hV
    (U := ⊤) (show b ∈ (⊤ : Opens B) from trivial)
  refine ⟨U, hb, res _ hU z, ?_⟩
  have hsub : p ⁻¹' {b} ⊆ (Opens.comap p U : Set X) :=
    fun y hy ↦ show p y ∈ U from (show p y = b from hy).symm ▸ hb
  have he := constantAlong_res J (Trace.incl (p ⁻¹' {b})) (Trace.top_le_tr hsub) hU z
  exact he.trans hz

end DirectImage

end ComplexGeometry
