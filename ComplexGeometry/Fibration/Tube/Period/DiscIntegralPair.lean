module

import ComplexGeometry.Fibration.Tube.Period.DiscIntegralEdge
import ComplexGeometry.Fibration.PuncturedDisc.DensePunctured
import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriodExtension
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap

/-!
# Two integral classes on the tube satisfying the prescribed relation in the direct image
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

variable [ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(M, B)) U)]

theorem exists_integralPair_period_tube
    {g : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U}
    (hg : HolomorphicModule.IsFrame _ g) (τ : ℂ)
    (hτ : (show HolomorphicFunction ℂ V from ⟨fun _ ↦ τ, contMDiff_const⟩) •
      localIntegralToHolomorphic hp V s = localIntegralToHolomorphic hp V t) :
    ∃ (n : ℕ) (_ : 0 < n) (x y : integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) U),
      integralFirstRestrict _ (inf_le_left : U ⊓ V ≤ U) (integralTubeEdge _ U x) =
        n • integralFirstRestrict _ (inf_le_right : U ⊓ V ≤ V) s ∧
      integralFirstRestrict _ (inf_le_left : U ⊓ V ≤ U) (integralTubeEdge _ U y) =
        n • integralFirstRestrict _ (inf_le_right : U ⊓ V ≤ V) t ∧
      (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
          localIntegralToHolomorphic hp U (integralTubeEdge _ U x) =
        localIntegralToHolomorphic hp U (integralTubeEdge _ U y) := by
  obtain ⟨n, hn, z, hz⟩ := exists_integralTubeEdge_of_integralFrame
    hp hpr hs e hd h b i hc hi (fun j : Bool ↦ if j then s else t)
  have hx := hz true
  have hy := hz false
  simp only [↓reduceIte] at hx
  simp only [Bool.false_eq_true, ↓reduceIte] at hy
  exact ⟨n, hn, z true, z false, hx, hy,
    localIntegralToHolomorphic_period_of_dense hp hg (dense_inter_of_punctured b i) n τ hx hy hτ⟩

end ComplexGeometry
