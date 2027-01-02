module

import ComplexGeometry.AnalyticSet.Hypersurface.ContainedHypersurface
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection

/-!
# Removing one component of an effective divisor
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} {M ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {c : ℂ → M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [PreconnectedSpace M] {Z : Set M}

/-- If a section has a zero and all its zeros belong to a given hypersurface,
one of the reduced components divides it. The quotient is still nonzero and
has no new zeros. -/
theorem exists_component_factor
    (hZ : IsAnalyticHypersurface E Z)
    (A : ↥(analyticComponents E Z) → LineCocycle E M M)
    (v : ∀ i, (A i).sections)
    (hv : ∀ i, (A i).IsReducedSection (v i) i.val)
    (hs : s ≠ 0) (hsZ : ∀ x, s.val x = 0 → x ∈ Z) (hz : ∃ x, s.val x = 0) :
    ∃ (i : ↥(analyticComponents E Z)) (a : (A i).Hom L),
      a.mapSections (v i) = s ∧ a ≠ 0 ∧ ∀ x, a.val x = 0 → x ∈ Z := by
  obtain ⟨C, hC, hsub⟩ := hZ.exists_component_subset
    (L.isAnalyticHypersurface_zero hs) hsZ hz
  let i : ↥(analyticComponents E Z) := ⟨C, hC⟩
  obtain ⟨a, ha⟩ := ((hv i).dividesSection_iff).mpr (fun x hx ↦ hsub hx)
  refine ⟨i, a, ha, ?_, ?_⟩
  · intro ha0
    apply hs
    rw [← ha, ha0]
    apply Subtype.ext
    funext x
    simp [Hom.mapSections_apply]
  · intro x hx
    apply hsZ x
    have hh := congrFun (congrArg Subtype.val ha) x
    simpa [Hom.mapSections_apply, hx] using hh.symm

end LineCocycle

end ComplexGeometry
