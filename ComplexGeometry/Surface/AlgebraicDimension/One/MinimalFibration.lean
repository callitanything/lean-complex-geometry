module

import ComplexGeometry.Surface.Elliptic.Canonical.FibrationFormula
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.KodairaDimension.Degree
import ComplexGeometry.Surface.AlgebraicDimension.One.Fibration

/-!
# The canonical bundle formula on a minimal surface of algebraic dimension one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

open CategoryTheory CurveDivisor

/-- The surface hypotheses alone supply the base, the relatively minimal
fibration and the data of the canonical bundle formula. -/
theorem IsMinimalSurface.exists_elliptic_formula_of_algebraicDimension_one
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 1) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B) (h : IsEllipticFibration E p), IsRelativelyMinimal E p ∧
      (kodairaDimension E X =
        if ellipticDegree h.holomorphic h.surjective < 0 then ⊥
        else if 0 < ellipticDegree h.holomorphic h.surjective then 1
        else if canonicalOrder E X ≠ 0 then 0 else ⊥) ∧
      ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage h.holomorphic) ∧
        structureEulerChar E X = -R.degree ∧
        let A := R.homLine (canonicalLine ℂ B)
        A.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
        Nonempty (((A.pullback h.holomorphic).tensor
          (multipleFiberLine h.holomorphic h.surjective)).Iso (canonicalLine E X)) ∧
        ∀ k : ℕ, plurigenus E X k =
          finrank ℂ (roundedLine A (multipleFiberCorrection h.holomorphic h.surjective) k).sections := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,h⟩ :=
    exists_ellipticFibration_of_algebraicDimension_one hm.dimension ha
  have hr := hm.isRelativelyMinimal p
  exact ⟨B,t,c,m,hT,hK,hC,hn,p,h,hr,h.kodairaDimension_eq hr,h.exists_canonical_formula hr⟩

end ComplexGeometry
