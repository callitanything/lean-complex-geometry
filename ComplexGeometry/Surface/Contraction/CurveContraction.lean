module

public import ComplexGeometry.Topology.Excision.ProperCollapse
import ComplexGeometry.Surface.Exceptional.ExceptionalNeighborhood
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import ComplexGeometry.Surface.Exceptional.Basic

/-!
# The underlying space of a contraction

Use the quotient topology of the original surface after identifying
the points of the given curve. The neighborhood comparison specifies
a chart around the collapsed point.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}

structure Contraction (e : E ≃L[ℂ] ℂ × ℂ) (i : RiemannSphere → X) where
  curve : IsEmbeddedRationalCurve E i
  localMap : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) (PointBlowup e (0 : E)) X ∞
  source : ∀ x, exceptional e (0 : E) x ∈ localMap.source
  agrees : ∀ x, localMap (exceptional e (0 : E) x) = i x

namespace Contraction

theorem of_exceptional [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]
    (e : E ≃L[ℂ] ℂ × ℂ) (C : IsExceptionalCurveOfFirstKind E i) :
    Nonempty (Contraction e i) := by
  obtain ⟨D,hD⟩ := ExceptionalNeighborhood.exists_neighborhood e C
  exact ⟨⟨C.toIsEmbeddedRationalCurve,D,fun x ↦ (hD x).1,fun x ↦ (hD x).2⟩⟩

def anchor (i : RiemannSphere → X) : range i := ⟨i infinity,mem_range_self _⟩

def Space (_ : Contraction e i) := PointCollapse (anchor i)

variable (D : Contraction e i)

instance : TopologicalSpace D.Space := inferInstanceAs (TopologicalSpace (PointCollapse (anchor i)))

def center : D.Space := PointCollapse.center (anchor i)

def project : X → D.Space := PointCollapse.project (anchor i)

def rep : D.Space → X := PointCollapse.rep (a := anchor i)

instance : Nonempty D.Space := ⟨D.center⟩

include D in
theorem compact_range : IsCompact (range i) := isCompact_range D.curve.holomorphic.continuous

theorem surjective : Surjective D.project := PointCollapse.surjective_project _

theorem continuous : Continuous D.project := PointCollapse.continuous_project _

@[simp] theorem project_rep (y : D.Space) : D.project (D.rep y) = y :=
  PointCollapse.project_rep _ _

theorem rep_project {x : X} (h : x ∉ range i) : D.rep (D.project x) = x :=
  PointCollapse.rep_project _ h

@[simp] theorem project_eq_center {x : X} : D.project x = D.center ↔ x ∈ range i :=
  PointCollapse.project_eq_center _

@[simp] theorem project_curve (x : RiemannSphere) : D.project (i x) = D.center :=
  (D.project_eq_center).mpr (mem_range_self x)

theorem fiber_center : D.project ⁻¹' {D.center} = range i := PointCollapse.fiber_center _

theorem fiber_ne_center {y : D.Space} (hy : y ≠ D.center) :
    D.project ⁻¹' {y} = {D.rep y} := PointCollapse.fiber_ne_center _ hy

instance [CompactSpace X] : CompactSpace D.Space := D.surjective.compactSpace D.continuous

instance [ConnectedSpace X] : ConnectedSpace D.Space := D.surjective.connectedSpace D.continuous

variable [T2Space X]

theorem proper : IsProperMap D.project :=
  PointCollapse.isProperMap_project _ D.compact_range

instance : T2Space D.Space := t2Space_of_proper_surjective D.proper D.surjective

def outside : OpenPartialHomeomorph D.Space X :=
  PointCollapse.away (anchor i) D.compact_range.isClosed

end Contraction

end ComplexGeometry
