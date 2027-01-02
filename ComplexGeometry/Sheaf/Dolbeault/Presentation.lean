module

public import ANNS.ChapterIII.DolbeaultCohomology

/-!
# Dolbeault cohomology of a presented bundle

A presentation gives a holomorphic bundle by frames over a chosen atlas. Its Dolbeault cohomology is
a vector space built from these data. On a compact Hausdorff complex manifold, comparison maps with
sheaf cohomology relate the classes for different coordinates.
-/

public noncomputable section

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation

namespace ComplexGeometry

/-- The Dolbeault cohomology in type `(p, q)` of a bundle given by a presentation `P` over the atlas
`A`: closed forms with values in the bundle modulo the image of the Dolbeault operator. The atlas and
the frames are part of the input. For a locally framed module `N` without a choice of coordinates use
`bundleDolbeaultCohomology`. On a compact Hausdorff manifold `bundleDolbeaultCoordinatesEquiv` compares
it with the presentation `(framedBundle E M e N hf).data`. -/
abbrev presentationDolbeaultCohomology {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (ANNS.ChapterIII.ComplexTangent.H r) V)]
    (P : HolBundle.Presentation A V r) (p q : ℕ) :=
  Dolbeault.Dol P p q

end ComplexGeometry
