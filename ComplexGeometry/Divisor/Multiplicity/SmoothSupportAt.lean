module

import ComplexGeometry.Manifold.Embedding.SliceCoordinates
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.LineBundle.Basic

/-!
# Smooth points of the support of an effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {s : L.sections}
  {x : X} {φ : ℂ × ℂ → X} {p : ℂ × ℂ} {F : ℂ × ℂ → ℂ}

/-- Smoothness is tested on the support. A point outside the zero set
automatically satisfies the condition. -/
def HasSmoothSupportAt (s : L.sections) (x : X) : Prop :=
  s.val x = 0 → IsHolomorphicSliceAt ℂ ℂ E {y | s.val y = 0} x

theorem isOpen_hasSmoothSupportAt (s : L.sections) :
    IsOpen {x | HasSmoothSupportAt s x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases h : s.val x = 0
  · exact (hx h).eventually.mono fun _ hp _ ↦ hp
  filter_upwards [(L.isOpen_nonzero s).mem_nhds h] with y hy
  exact fun h' ↦ (hy h').elim

theorem isSmoothHypersurface_iff_hasSmoothSupportAt (s : L.sections) :
    IsSmoothHypersurface ℂ E {y | s.val y = 0} ↔ ∀ x, HasSmoothSupportAt s x :=
  ⟨fun h ↦ h.slice,fun h ↦ ⟨isOpen_compl_iff.mp (L.isOpen_nonzero s),h⟩⟩

theorem HasSmoothSupportAt.comap {D Y κ : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [TopologicalSpace Y] [ChartedSpace D Y] {K : LineCocycle D Y κ} {t : K.sections}
    {y : Y} {g : Y → X} (hs : HasSmoothSupportAt s (g y))
    (hg : IsLocalDiffeomorphAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ g y)
    (he : ∀ᶠ w in 𝓝 y, t.val w = 0 ↔ s.val (g w) = 0) :
    HasSmoothSupportAt t y :=
  fun hy ↦ (hs (he.self_of_nhds.mp hy)).comap hg he

end LineCocycle

end ComplexGeometry
