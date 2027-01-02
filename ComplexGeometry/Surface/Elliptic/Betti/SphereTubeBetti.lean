module

import ComplexGeometry.Surface.Elliptic.Betti.SphereInvariantRank
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Fibration.LocalProduct.RegularProducts
import ComplexGeometry.Fibration.Plane.PunctureChart
import ComplexGeometry.Fibration.Plane.PunctureCover
import ComplexGeometry.Fibration.Plane.PuncturedSphere
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Counting invariant classes above a punctured sphere
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open DirectImage
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1) (hχ : structureEulerChar E X = 0)

include f ha hχ

theorem firstBettiNumber_punctured_sphere_tube
    {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty)
    (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hx : firstBettiNumber ↥(p ⁻¹' Sᶜ) ≠ ⊤) :
    firstBettiNumber ↥(p ⁻¹' Sᶜ) = ((Nat.card S - 1 + 2 : ℕ) : ℕ∞) := by
  let U : Opens RiemannSphere := ⟨Sᶜ,hs.isClosed.isOpen_compl⟩
  obtain ⟨c,hc⟩ := hs.exists_notMem
  let a : U := ⟨c,hc⟩
  obtain ⟨_,_,_,⟨e⟩⟩ := RiemannSphere.exists_punctured_plane hs hn
  let : SecondCountableTopology U := e.secondCountableTopology
  obtain ⟨D⟩ := nonempty_planeCover_sphere hs hn a
  have hreg (x : X) (h : p x = a.val) := hd x (h.symm ▸ hc)
  let : CompactSpace ↥(p ⁻¹' {a.val}) := isCompact_iff_compactSpace.mp
    (f.proper.isCompact_preimage isCompact_singleton)
  let : PathConnectedSpace ↥(p ⁻¹' {a.val}) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_fiber_of_one_regularFiber f.holomorphic f.proper hreg (f.connected a.val) _)
  have h := (hasLocalProducts_tube f.holomorphic f.proper f.surjective (U := U) hd).firstBettiNumber_tube D hx
  have hb : firstBettiNumber U = ((Nat.card S - 1 : ℕ) : ℕ∞) :=
    firstBettiNumber_punctured_sphere hs hn
  rw [hb,f.finrank_invariantFiberClasses_of_euler_zero ha hχ hd a,← ENat.natCast_add] at h
  exact h

end ComplexGeometry.IsEllipticFibration
