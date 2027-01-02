module

public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalPlurigenus
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Analysis.Hypersurface.Path.CodimensionTwo
public import ComplexGeometry.Curve.Divisor.Section.DivisorSections
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalDirectImage
public import TauCeti.Analysis.Complex.Hartogs

/-!
# Rounding the divisor obtained from all local ratios
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {q : B → ℚ} (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  (k : ℕ)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T1Space B] in
theorem floorDivisor_eq_roundedDivisor (hc : IsClosedMap p) :
    floorDivisor ho hc hs h k = roundedDivisor (ratioDivisor ho hc hs h) k := by
  ext b
  rw [floorDivisor_eq_floor, roundedDivisor_apply]

include hconn hK in
theorem plurigenus_eq_finrank_roundedLine :
    plurigenus E M k = Module.finrank ℂ (roundedLine A (ratioDivisor ho hpr.isClosedMap hs h) k).sections := by
  rw [plurigenus_of_vertical hp ho hs hpr hconn h A hK k,
    floorDivisor_eq_roundedDivisor hp ho hs h k hpr.isClosedMap]
  rfl

end ComplexGeometry.LineCocycle
