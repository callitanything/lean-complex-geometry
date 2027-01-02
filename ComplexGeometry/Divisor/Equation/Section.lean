module

public import ComplexGeometry.Divisor.Equation.CartierEquations
public import ComplexGeometry.LineBundle.Section.AssociatedIso
public import ComplexGeometry.LineBundle.Morphism.Iso
public import ComplexGeometry.LineBundle.Section.AssociatedSections
public import ComplexGeometry.LineBundle.Presentation
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# Cartier equations from a section

A section with dense nonzero locus gives local equations in the given line
frames. On each overlap their multiplier agrees with the original transition
factor. The canonical section of the resulting line recovers the original pair
up to the unique section-preserving isomorphism.
-/

public noncomputable section
open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
namespace CartierEquations

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)
  (s : L.sections) (hs : Dense {x | s.val x ≠ 0})

/-- The local coefficients of a section with dense nonzero locus. -/
@[expose] def ofSection : CartierEquations E M ι where
  domain := L.domain
  indexAt := L.indexAt
  mem_domain := L.mem_domain
  equation i := L.coeff s.val i
  regular i x hx := ((L.mem_sections_iff.mp s.property) i x hx).contMDiffAt
    ((L.domain i).isOpen.mem_nhds hx)
  nonzero i x hx := by
    apply ((mem_closure_iff_frequently.mp (hs x)).and_eventually
      ((L.domain i).isOpen.mem_nhds hx)).mono
    intro y hy
    exact (L.coeff_eq_zero_iff s.val hy.2).not.mpr hy.1
  agree i j x hi hj := L.locallyAssociatedAt_coeff s.val hi hj

/-- The equation obtained from a section is its coefficient in the given frame. -/
theorem ofSection_equation (i : ι) (x : M) :
    (ofSection L s hs).equation i x = L.coeff s.val i x := rfl

/-- On an overlap, the reconstructed factor is the original transition factor. -/
theorem ofSection_factor {i j : ι} {x : M} (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    (ofSection L s hs).factor i j x = L.factor i j x := by
  apply (ofSection L s hs).factor_eq hi hj
    ((L.regular i j x ⟨hi, hj⟩).contMDiffAt
      (((L.domain i).isOpen.inter (L.domain j).isOpen).mem_nhds ⟨hi,hj⟩)).continuousAt
  filter_upwards [(L.domain i).isOpen.mem_nhds hi, (L.domain j).isOpen.mem_nhds hj] with y hyi hyj
  exact L.coeff_change s.val hyi hyj

/-- The canonical section obtained from a section has the same preferred-frame values. -/
theorem ofSection_canonicalSection_apply (x : M) :
    (ofSection L s hs).canonicalSection.val x = s.val x := by
  change L.coeff s.val (L.indexAt x) x = s.val x
  exact L.coeff_indexAt s.val x

/-- Reconstructing a local equation from the canonical section recovers it on its domain. -/
theorem ofSection_canonicalSection_equation (D : CartierEquations E M ι) {i : ι} {x : M}
    (hx : x ∈ D.domain i) :
    (ofSection D.line D.canonicalSection D.dense_ne_zero).equation i x = D.equation i x :=
  D.coeff_canonicalSection hx

/-- The original line is isomorphic to the line reconstructed from its section. -/
def ofSectionIso : L.Iso (ofSection L s hs).line :=
  L.isoOfFactorEq (ofSection L s hs).line (by
    intro x
    filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
    exact (ofSection_factor L s hs (L.mem_domain y) hy).symm)

/-- The isomorphism acts as the identity on preferred-frame coefficients. -/
theorem ofSectionIso_apply (x : M) : (ofSectionIso L s hs).hom.val x = 1 := by rfl

/-- The canonical isomorphism sends the original section to the reconstructed one. -/
theorem ofSectionIso_sections : (ofSectionIso L s hs).sectionsEquiv s =
    (ofSection L s hs).canonicalSection := by
  apply Subtype.ext
  funext x
  rw [LineCocycle.Iso.sectionsEquiv_apply, ofSection_canonicalSection_apply]
  rw [ofSectionIso_apply, one_mul]

/-- There is a unique isomorphism from the original line carrying its section
to the canonical section reconstructed from its local equations. -/
theorem existsUnique_ofSection_iso :
    ∃! e : L.Iso (ofSection L s hs).line,
      e.sectionsEquiv s = (ofSection L s hs).canonicalSection := by
  refine ⟨ofSectionIso L s hs, ofSectionIso_sections L s hs, ?_⟩
  intro e he
  exact LineCocycle.iso_eq_of_dense hs (he.trans (ofSectionIso_sections L s hs).symm)

end CartierEquations
end ComplexGeometry
