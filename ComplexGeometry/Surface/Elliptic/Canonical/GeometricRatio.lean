module

import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveRatio
import ComplexGeometry.Surface.Fibration.Divisor.VerticalCanonicalFactor
import ComplexGeometry.Fibration.Curve.CurveSurjection
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatioUnique
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# Geometric meaning of the canonical direct image ratios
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
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)
  [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p) (hm : IsRelativelyMinimal E p)
  {S : Set B} (hS : S.Finite)
  {u : (A.pullback hp).Hom (canonicalLine E X)}
  (h : ∀ x, p x ∉ S → u.val x ≠ 0)
  (hc : IsConnected (p ⁻¹' {b})) [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

include hs hm hS h hc d

/-- The same integer gives the divisor of the evaluation, the ratio
of every component measured on transverse discs. -/
theorem exists_geometric_coefficient {q : ℚ} (hq : HasFiberRatioAt hp u b q) (h₁ : q < 1) :
    HasProportionalFiberAt hp u b q ∧
      ∃ n : ℕ, n < D.multiplicity ∧ q = (n : ℚ) / D.multiplicity ∧
        ∃ f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X)),
          f.mapSections (D.primitiveLine.powSection D.primitiveSection n) = u ∧
          ∀ x, f.val x = 0 → p x ∈ S \ {b} := by
  obtain ⟨n,f,he,hf⟩ := D.exists_vertical_canonical_factor hp b A d hs hm hS h hc
  have hnon : ∀ x, p x = b → f.val x ≠ 0 := fun x hx hz ↦ (hf x hz).2 hx
  have hprop := D.hasProportionalFiberAt_of_factor hp b hp.continuous.isClosedMap
    hc.nonempty he hnon
  have heq := hq.unique hprop.hasFiberRatioAt (isOpenMap_of_surjective_to_curve hp hs)
    hp.continuous.isClosedMap hs
  have hpos : (0 : ℚ) < D.multiplicity := by
    exact_mod_cast D.multiplicity_pos (connected_fiber_support hp b hc).nonempty
  rw [heq] at h₁ ⊢
  rw [div_lt_iff₀ hpos,one_mul] at h₁
  exact ⟨hprop,n,by exact_mod_cast h₁,rfl,f,he,hf⟩

theorem ratio_eq_zero_of_multiplicity_one {q : ℚ} (hq : HasFiberRatioAt hp u b q)
    (h₁ : q < 1) (he : D.multiplicity = 1) : q = 0 := by
  obtain ⟨_,n,hn,hq',_⟩ := D.exists_geometric_coefficient hp b A d hs hm hS h hc hq h₁
  rw [hq',show n = 0 by omega,Nat.cast_zero,zero_div]

theorem ratio_eq_zero_of_numericallyConnected {q : ℚ} (hq : HasFiberRatioAt hp u b q)
    (h₁ : q < 1) (hn : D.IsNumericallyConnected d) : q = 0 :=
  D.ratio_eq_zero_of_multiplicity_one hp b A d hs hm hS h hc hq h₁
    ((D.fiber_isNumericallyConnected_iff hp b d hc).mp hn)

end LineCocycle.IsCompactDivisor

end ComplexGeometry
