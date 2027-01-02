module

public import ComplexGeometryHRR.MetricFramePairing
public import ANNS.ChapterIII.DualCoefficients

@[expose] public section

/-! The metric dual coordinates are pairings with the original frame vectors. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped Bundle InnerProductSpace
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

/-- A coordinate of the dual map is the original metric pairing. -/
theorem metric_dual_coordinate (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V)
    (i : P.I) (x : X) (j : Fin r) :
    letI := modelTopology (H r) V
    letI := h.isFiniteRank
    letI : ∀ x, NormedAddCommGroup (V x) := h.fiberNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (V x) := h.fiberInnerProductSpace
    letI : ∀ x, FiniteDimensional ℂ (V x) := fun x ↦ finite_fiber (E := V) x
    ∀ v : V x,
      Dual.pack r (Dual.express P i x (conjugateMetricFiberEquiv (V x) (Bar.conjugate (V x) v))) j =
        inner ℂ v (P.write i x (Pi.single j 1)) := by
  let := modelTopology (H r) V
  let := h.isFiniteRank
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let : ∀ x, FiniteDimensional ℂ (V x) := fun x ↦ finite_fiber (E := V) x
  intro v
  change (conjugateMetricFiberEquiv (V x) (Bar.conjugate (V x) v))
    (P.write i x (Pi.single j 1)) = _
  rfl

end IndexInterop
