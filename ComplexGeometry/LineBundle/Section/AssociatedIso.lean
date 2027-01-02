module

import ComplexGeometry.LineBundle.Section.AssociatedSections
import ComplexGeometry.LineBundle.Section.OnSubset.Association
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Isomorphisms preserving sections with dense nonzero locus

A section with dense nonzero locus determines a section-preserving line
isomorphism uniquely. Local association is equivalent to the existence of
such an isomorphism.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {A : LineCocycle E M κ} {s : L.sections} {t : A.sections}

/-- Two line isomorphisms agreeing on a section with dense nonzero locus are equal. -/
theorem iso_eq_of_dense (hs : Dense {x | s.val x ≠ 0}) {e d : L.Iso A}
    (h : e.sectionsEquiv s = d.sectionsEquiv s) : e = d := by
  have hh : e.hom = d.hom := by
    apply eq_of_dense hs
    intro x hx
    apply mul_right_cancel₀ hx
    exact congrArg (fun u : A.sections ↦ u.val x) h
  cases e
  cases d
  congr

/-- A section-preserving line isomorphism exists uniquely exactly when the
local coefficients are associated at every point. -/
theorem existsUnique_iso_iff_locallyAssociated (hs : Dense {x | s.val x ≠ 0}) :
    (∃! e : L.Iso A, e.sectionsEquiv s = t) ↔
      ∀ x, ∃ i j, x ∈ L.domain i ∧ x ∈ A.domain j ∧
        LocallyAssociatedAt E (L.coeff s.val i) (A.coeff t.val j) x := by
  constructor
  · rintro ⟨e,he,_⟩ x
    refine ⟨L.indexAt x, A.indexAt x, L.mem_domain x, A.mem_domain x, ?_⟩
    exact associated_of_hom e.hom he (e.ne_zero x)
  · intro h
    obtain ⟨e,he⟩ := exists_iso_of_associated hs h
    exact ⟨e, he, fun d hd ↦ iso_eq_of_dense hs (hd.trans he.symm)⟩

end ComplexGeometry.LineCocycle
