module

public import ComplexGeometry.Surface.Exceptional.Coordinates.NormalCoordinateBounds
public import ComplexGeometry.Analysis.Gluing.Normal.NormalCoefficients
public import ComplexGeometry.Surface.Exceptional.Coordinates.NormalCoordinateChange
public import ComplexGeometry.Surface.Exceptional.Normal.NormalFrameAnalytic
public import ComplexGeometry.Surface.Exceptional.Normal.NormalFrameBounds
public import ComplexGeometry.Analysis.Gluing.Arc.InverseArc
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# Solving the analytic coordinate equations of a curve of the first kind
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open ProjectiveGrowth

namespace Atlas

variable (T : Atlas P) {p q r : ↥T.centers}

def linear (C : IsEmbeddedRationalCurve E i) (H : T.Expansions) :
    LinearPatches T.affineCover E where
  move := T.move
  chain := T.move_comp
  analytic := T.analytic_move C
  bound := H.scale * H.scale
  pos := one_le_mul_of_one_le_of_one_le H.pos H.pos
  norm := H.norm_move

def quotient (C : IsEmbeddedRationalCurve E i) (H : T.Expansions) :
    (T.linear C H).NegativeNormal where
  tangent p := affineTangent E i p.val
  lift p := (T.frame p).affineLift
  along p z := ((T.frame p).affineAlong z).toLinearMap
  project p z := (affineProject P p.val z).toLinearMap
  analytic_tangent hp := (T.good_affine hp).analytic_tangent
  analytic_lift hp := (T.good_affine hp).analytic_lift
  analytic_along hp := (T.good_affine hp).analytic_along
  analytic_project hp := (T.good_affine hp).analytic_project
  along_tangent hp := (T.good_affine hp).affineAlong_tangent
  project_tangent hp := (T.good_affine hp).affineProject_tangent
  project_lift hp := (T.good_affine hp).affineProject_lift
  resolve hp := (T.good_affine hp).resolve
  move_tangent := T.move_tangent
  project_move := T.project_move
  bound := T.bound ^ 3
  pos := one_le_pow₀ T.pos
  norm_tangent hp := (T.good_affine hp).norm_tangent (T.size_le hp)
  norm_lift hp := Frame.Good.norm_lift (T.size_le hp)
  norm_along hp := Frame.Good.norm_along (T.size_le hp)
  norm_project hp := (T.good_affine hp).norm_project (T.size_le hp)

def changes (C : IsEmbeddedRationalCurve E i) (H : T.Expansions) :
    (T.linear C H).Changes where
  change := T.change
  zero _ hq := T.change_zero _ hq
  compose _ hq hr := T.change_compose _ hq hr
  analytic := T.analytic_change C
  linear _ _ := T.derivative_change _ _ _
  expansion := H.series
  series := H.valid
  scale := H.scale
  pos := H.pos
  norm hp hq m hm := H.bound hp hq m (by omega)

structure Arcs where
  embedded : IsEmbeddedRationalCurve E i
  expansions : T.Expansions
  sol : (T.changes embedded expansions).Solution (T.quotient embedded expansions)

theorem exists_arcs (C : IsEmbeddedRationalCurve E i) : Nonempty T.Arcs := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨H⟩ := T.exists_expansions C
  obtain ⟨S⟩ := (T.changes C H).exists_solution (T.quotient C H)
  exact ⟨⟨C,H,S⟩⟩

end Atlas

end ExceptionalNeighborhood

end ComplexGeometry
