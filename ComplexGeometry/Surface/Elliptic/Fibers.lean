module

import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Curve.RiemannRoch.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Smooth elliptic fibers outside a finite set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X] [Nontrivial B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {S : Set B} (hS : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

/-- Genus in a specified atlas for an embedded curve. -/
def EmbeddedAtlas.genus {Z : Set X} (a : EmbeddedAtlas ℂ E Z) : ℕ :=
  @curveGenus Z _ a.chartedSpace

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [PreconnectedSpace X] in
theorem EmbeddedAtlas.order_eq_one_iff {Z : Set X} (a : EmbeddedAtlas ℂ E Z)
    (hz : IsCompact Z) (hz' : IsConnected Z) :
    a.order = 1 ↔ a.genus = 1 := by
  let := a.chartedSpace
  let := a.isManifold
  let := isCompact_iff_compactSpace.mp hz
  let := isConnected_iff_connectedSpace.mp hz'
  change canonicalOrder ℂ Z = 1 ↔ curveGenus Z = 1
  rw [canonicalOrder_curve]
  split <;> simp_all

omit [CompactSpace B] [Nontrivial B] in
include hp hS hc in
theorem isOpenMap_and_connected_fibers_off_finite :
    IsOpenMap p ∧ Surjective p ∧ ∀ b, IsConnected (p ⁻¹' {b}) := by
  apply isOpenMap_and_connected_fibers hp hp.continuous.isProperMap
  exact Filter.eventually_of_mem (compl_mem_codiscrete_iff.mpr ⟨hS.isClosed,hS.isDiscrete⟩) hc

omit [CompactSpace B] [ConnectedSpace B] [PreconnectedSpace X] [Nontrivial B] in
include hc in
theorem order_one_of_genus_one
    (hg : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).genus = 1) :
    ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = 1 :=
  fun b hb ↦ ((regularFiberAtlas e hp b (hd b hb)).order_eq_one_iff
    (isClosed_singleton.preimage hp.continuous).isCompact (hc b hb)).mpr (hg b hb)

end ComplexGeometry
