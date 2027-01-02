module

public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.Surface.Intersection.Twisted.Cutoff
public import ComplexGeometry.Surface.Intersection.Twisted.TangentCore

/-!
# Evaluation of a tangent field on a section of its source line
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem closed_line_zero {s : X → ℂ} (hs : InCore L.bundleCore s) :
    IsClosed {x | s x = 0} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have hn : L.bundleCore.coordChange (L.indexAt x) (L.indexAt x) x (s x) ≠ 0 := by
    rw [L.bundleCore.coordChange_self _ _ (L.mem_domain x)]
    exact hx
  filter_upwards [(hs x).eventually_ne hn] with y hy
  exact fun hz ↦ hy (by rw [hz,map_zero])

omit [FiniteDimensional ℂ E] in
theorem frame_apply (x y : X) (hy : y ∈ (vectorCore L).baseSet x) (a : ℂ) (v : E) :
    tangentCoordChange 𝓘(ℂ,E) y x y (a • v) =
      L.bundleCore.coordChange (L.indexAt y) (L.indexAt x) y a •
        (vectorCore L).coordChange y x y v := by
  change _ = (L.factor (L.indexAt y) (L.indexAt x) y * a) •
    L.factor (L.indexAt x) (L.indexAt y) y • tangentCoordChange 𝓘(ℂ,E) y x y v
  rw [map_smul, smul_smul, mul_comm _ a, mul_assoc, mul_comm (L.factor _ _ _) _, ← L.comp _ _ _ y (L.mem_domain y) hy.2
     (L.mem_domain y), L.self _ y (L.mem_domain y), mul_one]

omit [FiniteDimensional ℂ E] in
theorem continuous_evaluation {s : X → ℂ} {V : X → E}
    (hs : InCore L.bundleCore s) (hv : InCore (vectorCore L) V) :
    Continuous fun x ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℂ,E)) x (s x • V x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  refine (FiberBundle.continuousAt_section E (E := TangentSpace 𝓘(ℂ,E))
    (s := fun x ↦ s x • V x) x).mpr ?_
  apply ((hs x).smul (hv x)).congr
  filter_upwards [((vectorCore L).isOpen_baseSet x).mem_nhds
    ((vectorCore L).mem_baseSet_at x)] with y hy
  exact (frame_apply L x y hy (s y) (V y)).symm

end ComplexGeometry.SurfaceIndex
