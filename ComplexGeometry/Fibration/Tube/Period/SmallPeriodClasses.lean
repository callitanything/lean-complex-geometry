module

import ComplexGeometry.Fibration.Tube.Period.DiscPeriodClasses
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
import ComplexGeometry.Curve.Topology.CurveHomology
import ComplexGeometry.Fibration.RegularValue.IsolatedCriticalDisc

/-!
# Integral period classes near an irreducible fiber of a proper map to a curve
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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))
  (d : E ≃ₗ[ℂ] F × ℂ)
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) (regularValueOpen d hp hpr)}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hs hc h

theorem exists_disc_period_classes_curve (b : B)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b}))
    {O : Opens B} (hb : b ∈ O) {g : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) O}
    (hg : HolomorphicModule.IsFrame _ g) (τ : ℂ)
    (hτ : (show HolomorphicFunction ℂ (regularValueOpen d hp hpr) from
        ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp _ s = localIntegralToHolomorphic hp _ t) :
    let V := regularValueOpen d hp hpr
    ∃ W : Opens B, b ∈ W ∧ W ≤ O ∧ Nonempty (↥W ≃ₜ ℂ) ∧
      (∀ z, p z ∈ W → p z ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z)) ∧
      ∃ (n : ℕ) (_ : 0 < n) (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) W),
        (∀ (a : W) (ha : a.val ∈ V),
          BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 x =
            n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha s ∧
          BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 y =
            n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha t) ∧
        τ • integralHolomorphicClass E (fiberTube hp.continuous W) 1 x =
          integralHolomorphicClass E (fiberTube hp.continuous W) 1 y := by
  obtain ⟨U, hbU, hUO, ⟨e⟩, hd⟩ := exists_disc_off_criticalValues hp hpr b (O.isOpen.mem_nhds hb)
  have i : ∀ y ∈ U, y ≠ b → y ∈ regularValueOpen d hp hpr := by
    intro y hy hn
    apply (mem_regularValueOpen d hp hpr y).mpr
    intro x hx
    exact hd x (hx.symm ▸ hy) (hx ▸ hn)
  have hcU : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}) := by
    intro y _
    exact (isConnected_fiber_curve hp hs hc hpr y).isPreconnected
  have hgU := hg.restrict (show U ≤ O from hUO)
  obtain ⟨W, hbW, hWU, hW, n, hn, x, y, hv, he⟩ :=
    exists_disc_period_classes hp hpr hs e
      (fun x hx ↦ (mem_regularValueOpen d hp hpr (p x)).mp hx x rfl)
      h ⟨b, hbU⟩ i hcU hi hgU τ hτ
  refine ⟨W, hbW, hWU.trans hUO, hW, ?_, n, hn, x, y, hv, he⟩
  intro z hz hne
  exact hd z (hWU hz) hne

end ComplexGeometry
