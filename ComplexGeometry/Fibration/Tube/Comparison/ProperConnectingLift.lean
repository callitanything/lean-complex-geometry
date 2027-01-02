module

import ComplexGeometry.Sheaf.Cohomology.Compact.CompactFlasqueConnecting
public import ComplexGeometry.Sheaf.InverseImage.Along.ProjectionAlong
public import Mathlib.Topology.Sheaves.Flasque
import ComplexGeometry.Fibration.Curve.PulledParameter

/-!
# Representing an inverse image class over a tube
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

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p)
  {T : ShortComplex (AbSheaf (TopCat.of X))} (hT : T.ShortExact)
  {U : Opens B} (b : B) (hb : b ∈ U)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

include hp

include hb in
theorem exists_tube_lift (hf : TopCat.Sheaf.IsFlasque T.X₂)
    (y : Hs ((BaseMap.inv (Trace.incl (X := TopCat.of X) (p ⁻¹' {b}))).obj T.X₁) 1) :
    ∃ (V : Opens B) (_ : V ≤ U) (hv : b ∈ V) (s : S T.X₃.obj (Opens.comap p V)),
      alongConnecting (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) hT
        (top_le_tube p (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (b := b) (fun x ↦ x.property) hv) s = y := by
  have hcompact : IsCompact (p ⁻¹' {b}) := hp.isCompact_preimage isCompact_singleton
  obtain ⟨W, hW, t, ht⟩ := exists_alongConnecting_of_flasque hcompact hT hf y
  obtain ⟨V, hv, e, hV⟩ := exists_fiberTube_le p.continuous hp.isClosedMap hW hb
  refine ⟨V, e, hv, res _ hV t, ?_⟩
  have he := alongConnecting_res (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) hT
    (top_le_tube p (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) (fun x ↦ x.property) hv) hV t
  exact he.trans ht

end DirectImage

end ComplexGeometry
