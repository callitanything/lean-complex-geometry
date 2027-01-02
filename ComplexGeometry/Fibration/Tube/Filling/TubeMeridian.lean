module

import ComplexGeometry.Fibration.Tube.Filling.FiberMeridian
import ComplexGeometry.AnalyticSet.Component.IrreducibleOpen
public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
import ComplexGeometry.Topology.Map.Connected.ProperTrace
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# A meridian of an irreducible central fiber in a disc tube
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  {W : Opens B} (hw : ∀ y, y ∈ W ↔ y ∈ U ∧ y ≠ b.val) (a : W)

include hpr hs e hw a in
omit [T2Space M] in
theorem exists_tubeMeridian_ker_of_irreducible
    (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val})) :
    let V := Opens.comap (ContinuousMap.subtypeVal (U : Set B)) W
    let q := tubeProjection hp.continuous U
    let hq := continuous_tubeProjection hp.continuous U
    ∃ u ∈ componentMeridians E (q ⁻¹' {b}) (fiberTube hq V) (q ⁻¹' {b}),
      LinearMap.ker (RationalHomology.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(fiberTube hq V, fiberTube hp.continuous U)) 1) =
        Submodule.span ℚ {IntegralHomology.toRational (fiberTube hq V) 1 u} ∧
      RationalHomology.map ((⟨q, hq⟩ : C(fiberTube hp.continuous U, ↥U)).restrictPreimage V) 1
        (IntegralHomology.toRational (fiberTube hq V) 1 u) ≠ 0 := by
  let : ConnectedSpace U := e.connectedSpace_iff.mpr inferInstance
  let : ParacompactSpace U := e.paracompactSpace_iff.mpr inferInstance
  let : ContractibleSpace U := e.contractibleSpace_iff.mpr inferInstance
  have hU : IsConnected (U : Set B) := isConnected_iff_connectedSpace.mpr inferInstance
  have hf (y : B) (hy : y ∈ U) : IsConnected (p ⁻¹' {y}) := ⟨hs y, hc y hy⟩
  let : ConnectedSpace (fiberTube hp.continuous U) :=
    isConnected_iff_connectedSpace.mp (isConnected_preimage_of_closedMap hpr.isClosedMap hU hf)
  let V := Opens.comap (ContinuousMap.subtypeVal (U : Set B)) W
  let q := tubeProjection hp.continuous U
  have hq := contMDiff_tubeProjection hp U
  have hbsub : p ⁻¹' {b.val} ⊆ fiberTube hp.continuous U := by
    intro x hx
    change p x ∈ U
    have he : p x = b.val := hx
    rw [he]
    exact b.property
  have hirr : IsIrreducibleAnalyticSubset E (q ⁻¹' {b}) := by
    have hh := hi.onOpen hbsub
    convert hh using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun he ↦ congrArg Subtype.val he, fun he ↦ Subtype.ext he⟩
  have hv : ∀ y : U, y ∈ V ↔ y ≠ b := by
    intro y
    change y.val ∈ W ↔ y ≠ b
    rw [hw]
    simp only [y.property, true_and]
    exact ⟨fun h he ↦ h (congrArg Subtype.val he), fun h he ↦ h (Subtype.ext he)⟩
  let a' : V := ⟨⟨a.val, (hw a.val).mp a.property |>.1⟩, a.property⟩
  exact exists_fiberMeridian_ker_of_irreducible hq
    (isProperMap_tubeProjection hp.continuous hpr U)
    (surjective_tubeProjection hp.continuous hs U) b hv a' hirr

end ComplexGeometry
