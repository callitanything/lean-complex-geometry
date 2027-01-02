module

public import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
public import ComplexGeometry.Manifold.Flow.Global.Basic
public import ComplexGeometry.Topology.Lattice.TranslationPeriods
public import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.Flow.Global.RegularFiberFlow
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# The orbit of a regular point in a one-dimensional fiber
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEntireFiberFlow

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}
  {U : Set B}
  {b : B} (hF : IsEntireFiberFlow p V U F) (hb : b ∈ U)

/-- The orbit viewed in the level set with its subspace topology. -/
def orbit (hF : IsEntireFiberFlow p V U F) (hb : b ∈ U)
    (y : ↥(p ⁻¹' {b})) (t : ℂ) : ↥(p ⁻¹' {b}) :=
  ⟨F t y.val, (hF.projection (by rw [show p y.val = b from y.property]; exact hb) t).trans y.property⟩

theorem orbit_zero (y : ↥(p ⁻¹' {b})) : hF.orbit hb y 0 = y :=
  Subtype.ext (hF.initial (show p y.val ∈ U from by rw [show p y.val = b from y.property]; exact hb))

theorem periods_orbit (y : ↥(p ⁻¹' {b})) :
    translationPeriods (hF.orbit hb y) = translationPeriods (fun z ↦ F z y.val) := by
  ext t
  exact ⟨fun h z ↦ congrArg Subtype.val (h z),fun h z ↦ Subtype.ext (h z)⟩

theorem injective_trajectory {γ : ℂ → X} (hγ : IsHolomorphicTrajectory V γ)
    (hn : V (γ t) ≠ 0) : Injective (modelDifferential ℂ E γ t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have he : a • V (γ t) = 0 := by
    rw [← hγ.velocity,← map_smul,smul_eq_mul,mul_one,ha]
  exact (smul_eq_zero.mp he).resolve_right hn

theorem local_orbit (A : EmbeddedAtlas ℂ E (p ⁻¹' {b}))
    (hn : ∀ x, p x = b → V x ≠ 0) (y : ↥(p ⁻¹' {b})) :
    letI := A.chartedSpace
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (hF.orbit hb y) := by
  let := A.chartedSpace
  let := A.isManifold
  have hy : p y.val ∈ U := by rw [show p y.val = b from y.property]; exact hb
  have hγ := hF.trajectory hy
  have hφ := A.contMDiff_iff (f := hF.orbit hb y) |>.mpr hγ.holomorphic
  apply isLocalDiffeomorph_of_injective_mfderiv hφ
  intro z u v he
  have hh := injective_trajectory (t := z) hγ (hn _ (hF.orbit hb y z).property)
  change Injective (modelDifferential ℂ E (Subtype.val ∘ hF.orbit hb y) z) at hh
  unfold modelDifferential at hh
  rw [mfderiv_comp z (A.contMDiff_val.contMDiffAt.mdifferentiableAt (by simp))
    ((hφ z).mdifferentiableAt (by simp))] at hh
  exact hh (congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) Subtype.val (hF.orbit hb y z)) he)

end ComplexGeometry.IsEntireFiberFlow
