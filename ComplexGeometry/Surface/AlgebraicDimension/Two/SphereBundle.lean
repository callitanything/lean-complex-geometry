module

import ComplexGeometry.Surface.Classification.LowGenusFibers
import ComplexGeometry.Manifold.FiberBundle.BundleFiberAtlas
import ComplexGeometry.Manifold.FiberBundle.BundleSubmersion
import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.FiberBundle.BundleSection
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Kodaira dimension of a holomorphic projective line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : X → B}

/-- One fiber of the bundle suffices. No global lifting of the
transition functions to linear transformations is required. -/
theorem IsHolomorphicFiberBundle.kodairaDimension_eq_bot_of_sphere
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    kodairaDimension E X = ⊥ := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hd : ∀ y, p y = p x → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y) :=
    fun y _ ↦ h.surjective_mfderiv y
  have hc : IsConnected (p ⁻¹' {p x}) := ⟨⟨x,rfl⟩,h.isPreconnected_fiber _⟩
  apply kodairaDimension_eq_bot_of_genus_zero_fiber h.1 h.2.1 (p x) e hd hc
  let a := regularFiberAtlas e h.1 (p x) hd
  let := a.chartedSpace
  let := a.isManifold
  let := isConnected_iff_connectedSpace.mp hc
  let := isCompact_iff_compactSpace.mp ((isClosed_singleton (x := p x)).preimage h.1.continuous).isCompact
  obtain ⟨u⟩ := h.exists_atlasEquiv a
  exact (curveGenus_eq_zero_iff_sphere _).mpr ⟨u.symm⟩

end ComplexGeometry
