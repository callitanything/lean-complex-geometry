module

import ComplexGeometry.Fibration.Tube.Period.DiscIntegralPair
import ComplexGeometry.Fibration.Tube.Period.Restriction
import ComplexGeometry.Fibration.Tube.Period.TubeEdgeMultiple
import ComplexGeometry.Fibration.Plane.PlaneNeighborhood
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeRestrict
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeValues
import ComplexGeometry.Fibration.Tube.Period.DiscIntegralEdge

/-!
# A single integral multiple and a holomorphic cohomology relation on a smaller disc
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) [SecondCountableTopology M]
  {V : Opens B} (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hs e hd h

variable (b : U) (i : ∀ y ∈ U, y ≠ b.val → y ∈ V)
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))

include i hc hi

theorem exists_disc_period_classes
    {g : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U}
    (hg : HolomorphicModule.IsFrame _ g) (τ : ℂ)
    (hτ : (show HolomorphicFunction ℂ V from ⟨fun _ ↦ τ, contMDiff_const⟩) •
      localIntegralToHolomorphic hp V s = localIntegralToHolomorphic hp V t) :
    ∃ W : Opens B, b.val ∈ W ∧ W ≤ U ∧ Nonempty (↥W ≃ₜ ℂ) ∧
      ∃ (n : ℕ) (_ : 0 < n) (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) W),
        (∀ (a : W) (ha : a.val ∈ V),
          BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 x =
            n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha s ∧
          BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 y =
            n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha t) ∧
        τ • integralHolomorphicClass E (fiberTube hp.continuous W) 1 x =
          integralHolomorphicClass E (fiberTube hp.continuous W) 1 y := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(M, B)) U) :=
    DirectImage.paracompact_open _
  obtain ⟨n, hn, x, y, hx, hy, he⟩ :=
    exists_integralPair_period_tube hp hpr hs e hd h b i hc hi hg τ hτ
  obtain ⟨T, hTU, hbT, hT⟩ := exists_tube_period hp b.property τ x y he
  obtain ⟨W, hbW, hWT, hW⟩ := exists_plane_neighborhood (T.isOpen.mem_nhds hbT)
  have hWU : W ≤ U := hWT.trans hTU
  let : ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(M, B)) W) :=
    DirectImage.paracompact_open _
  let x' := integralTubeRestrict (⟨p, hp.continuous⟩ : C(M, B)) hWU x
  let y' := integralTubeRestrict (⟨p, hp.continuous⟩ : C(M, B)) hWU y
  have hx' := integralTubeEdge_restrict_multiple (⟨p, hp.continuous⟩ : C(M, B)) hpr hWU n x s hx
  have hy' := integralTubeEdge_restrict_multiple (⟨p, hp.continuous⟩ : C(M, B)) hpr hWU n y t hy
  refine ⟨W, hbW, hWU, hW, n, hn, x', y', ?_, hT hWU hWT⟩
  intro a ha
  constructor
  · have hv := (integralTubeEdge_restrict_iff (⟨p, hp.continuous⟩ : C(M, B)) hpr x' (n • s)).mp
      (by simpa only [map_nsmul] using hx') a ha
    simpa only [map_nsmul] using hv
  · have hv := (integralTubeEdge_restrict_iff (⟨p, hp.continuous⟩ : C(M, B)) hpr y' (n • t)).mp
      (by simpa only [map_nsmul] using hy') a ha
    simpa only [map_nsmul] using hv

end ComplexGeometry
