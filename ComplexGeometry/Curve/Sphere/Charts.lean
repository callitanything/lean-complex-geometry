module

public import ComplexGeometry.Curve.Sphere.Inversion
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The two affine charts of the Riemann sphere

At a finite point the chart is the ordinary complex coordinate. Use
the reciprocal coordinate at infinity.
-/

public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.RiemannSphere

@[expose] def affine : OpenPartialHomeomorph RiemannSphere ℂ where
  toFun p := p.elim 0 id
  invFun := OnePoint.some
  source := {infinity}ᶜ
  target := univ
  map_source' := by
    intro x hx
    trivial
  map_target' := by
    intro x hx
    exact OnePoint.coe_ne_infty x
  left_inv' := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe x => rfl
  right_inv' := by
    intro x hx
    rfl
  open_source := by
    exact OnePoint.isClosed_infty.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe x =>
        apply OnePoint.continuousAt_coe.mpr
        exact continuousAt_id
  continuousOn_invFun := OnePoint.continuous_coe.continuousOn

@[expose] def atInfinity : OpenPartialHomeomorph RiemannSphere ℂ :=
  inversion.toOpenPartialHomeomorph.trans affine

@[simp] theorem affine_coe (z : ℂ) : affine ↑z = z := by
  rfl

@[simp] theorem affine_symm (z : ℂ) : affine.symm z = ↑z := by
  rfl

@[simp] theorem atInfinity_infinity : atInfinity infinity = 0 := by
  rfl

@[simp] theorem atInfinity_coe (z : ℂ) : atInfinity ↑z = z⁻¹ := by
  change affine (reciprocal ↑z) = z⁻¹
  by_cases hz : z = 0
  · subst z
    rw [reciprocal_zero]
    simp [affine]
  · rw [reciprocal_coe hz, affine_coe]

theorem atInfinity_symm (z : ℂ) : atInfinity.symm z = reciprocal ↑z := by
  rfl

@[simp] theorem mem_atInfinity_source (x : RiemannSphere) :
    x ∈ atInfinity.source ↔ x ≠ ↑(0 : ℂ) := by
  change x ∈ (inversion.toOpenPartialHomeomorph.trans affine).source ↔ _
  rw [OpenPartialHomeomorph.trans_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_univ,
    true_and, mem_preimage]
  change reciprocal x ≠ infinity ↔ x ≠ ↑(0 : ℂ)
  constructor
  · intro h hx
    subst x
    exact h reciprocal_zero
  · intro h hx
    apply h
    apply reciprocal_involutive.injective
    simpa using hx

@[simp] theorem atInfinity_target : atInfinity.target = univ := by
  change (inversion.toOpenPartialHomeomorph.trans affine).target = univ
  rw [OpenPartialHomeomorph.trans_target]
  simp [affine]

/-- The two charts of the Riemann sphere. The preferred chart is `affine` at finite points
and `atInfinity` at infinity. Use `open scoped RiemannSphere` to activate the instance. -/
@[expose, instance_reducible] def sphereCharts : ChartedSpace ℂ RiemannSphere where
  atlas := {affine, atInfinity}
  chartAt p := p.elim atInfinity (fun _ ↦ affine)
  mem_chart_source := by
    intro p
    induction p using OnePoint.rec with
    | infty => simp
    | coe z => simp [affine]
  chart_mem_atlas := by
    intro p
    induction p using OnePoint.rec with
    | infty => simp
    | coe z => simp

attribute [scoped instance] sphereCharts

@[simp] theorem chartAt_coe (z : ℂ) : chartAt ℂ (↑z : RiemannSphere) = affine := by
  rfl

@[simp] theorem chartAt_infinity : chartAt ℂ infinity = atInfinity := by
  rfl

end ComplexGeometry.RiemannSphere
