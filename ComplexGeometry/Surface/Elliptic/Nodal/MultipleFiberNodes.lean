module

public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
import ComplexGeometry.Surface.Normalization.FiniteNormalization
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberExtension
import ComplexGeometry.Surface.Elliptic.Component.GenusOneMultiplicity
public import ComplexGeometry.Curve.Normalization.LocalDefect
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Multiple.ReducedMultipleFiber
import ComplexGeometry.Surface.Normalization.Branch.DoubleBranches
import ComplexGeometry.Surface.Normalization.DeltaInvariant
import ComplexGeometry.Surface.Normalization.Euler

/-!
# Only transverse double points occur on multiple elliptic fibers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)

variable [CompactSpace X] (hmin : IsRelativelyMinimal E p)
  (hk : D.degree d (canonicalLine E X) = 0) (hm : 1 < D.multiplicity)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] {i : Y → X}
  (hi : IsCurveNormalization E (p ⁻¹' {b}) i)

include hc hmin hk hm

theorem smooth_or_node_of_multiple {x : X} (hx : p x = b) :
    IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x ∨ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x := by
  have hr := D.primitive_isReduced_of_multiple hp b hc d hmin hk hm
  obtain ⟨Y,tY,cY,mY,hY,kY,j,hj⟩ := hr.isAnalyticHypersurface.exists_compact_normalization d
  exact hj.smooth_or_node d (D.extendsEqualValues_of_multiple hp b hc d hmin hk hm hj) hx

include hi in
theorem delta_of_singular_multiple {x : X} (hx : p x = b)
    (hn : ¬ IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x) : hi.delta x = 1 := by
  have hr := D.primitive_isReduced_of_multiple hp b hc d hmin hk hm
  let := hi.finiteDimensional_defect d hr.isAnalyticHypersurface x
  have he := D.extendsEqualValues_of_multiple hp b hc d hmin hk hm hi
  have hδ := (hi.card_eq_delta_add_one_iff (x := x) hx).mpr (he x)
  obtain ⟨y,z,hn',hp'⟩ := hi.exists_pair_of_singular d he (x := x) hx hn
  rw [Nat.card_coe_set_eq,hp',ncard_pair hn'] at hδ
  omega

omit hk in
theorem smooth_or_node_of_genus_one [PreconnectedSpace X] [CompactSpace B] [ConnectedSpace B]
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
    (hd : ∀ y, p y = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y))
    (hg : (regularFiberAtlas e hp c hd).genus = 1) {x : X} (hx : p x = b) :
    IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x ∨ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x := by
  have hd' : finrank ℂ E = 2 := e.finrank_eq.trans (by simp [finrank_prod])
  exact D.smooth_or_node_of_multiple hp b hc hd' hmin
    (D.canonical_degree_of_genus_one hp b hc hd' e c hd hg) hm hx

end LineCocycle.IsCompactDivisor

end ComplexGeometry
