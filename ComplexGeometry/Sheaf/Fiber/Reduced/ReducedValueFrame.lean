module

import ComplexGeometry.Sheaf.Module.Frame.FrameNonvanishing
import ComplexGeometry.Sheaf.Fiber.Reduced.ReducedValueZero
public import ComplexGeometry.Sheaf.Fiber.Reduced.LocalReducedValue

/-!
# A frame from nonvanishing on the reduced fibers
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

variable {U : Opens N}

/-- A fiberwise nonzero section of a locally free first direct image of
rank one is a frame, even when the fiber dimensions jump. -/
theorem isFrame_of_localReducedValue_ne_zero
    (hl : ∀ x : U, ∃ V : Opens N, V ≤ U ∧ x.val ∈ V ∧
      ∃ t : HolomorphicModule.onOpen (holomorphicFirstDirectImage hf) V,
        HolomorphicModule.IsFrame (holomorphicFirstDirectImage hf) t)
    {s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hf) U}
    (hn : ∀ x : U, localReducedValue hf x.val x.property s ≠ 0) :
    HolomorphicModule.IsFrame (holomorphicFirstDirectImage hf) s := by
  apply HolomorphicModule.isFrame_of_no_vanishing_factor hl
  intro V e x r t hr he
  have h := congrArg (localReducedValue hf x.val x.property) he
  rw [localReducedValue_res, localReducedValue_smul_eq_zero hf x.val x.property hr] at h
  exact hn ⟨x.val, e x.property⟩ h

end ComplexGeometry
