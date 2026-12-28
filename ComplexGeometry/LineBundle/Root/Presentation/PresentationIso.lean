module

public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.LineBundle.Section.ScalarSection

/-!
# A root presentation from an isomorphism identifying a power with a function
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : Type} {L : LineCocycle E M ι}
  (T : HolomorphicFunction E M) (v : L.sections) {n : ℕ}
  (e : (LineCocycle.trivial E M).Iso (L.power n))
  (h : e.sectionsEquiv (LineCocycle.scalarSection T) = L.powSection v n)

include h in
theorem equation_of_iso (x : M) : v.val x ^ n / e.hom.val x = T x := by
  have hh := congrArg (fun s : (L.power n).sections ↦ s.val x) h
  simp only [Iso.sectionsEquiv_apply, powSection_apply] at hh
  change e.hom.val x * T x = v.val x ^ n at hh
  exact (div_eq_iff (e.ne_zero x)).2 (by simpa [mul_comm] using hh.symm)

/-- Present a function as a power in the frame defined by a line bundle isomorphism. -/
def ofIso (hn : 0 < n) : RootPresentation E T where
  Index := ι
  line := L
  sectionOf := v
  multiplicity := n
  positive := hn
  frame := ⟨e.hom.val, (L.power n).mem_hom_trivial_iff.mp e.hom.property⟩
  nonzero := e.ne_zero
  equation := equation_of_iso T v e h

end RootPresentation

end ComplexGeometry
