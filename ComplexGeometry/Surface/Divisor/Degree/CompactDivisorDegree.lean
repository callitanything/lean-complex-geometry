module

public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# Degrees on compact divisors via normalizations and component multiplicities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A)

/-- The degree of a line on the normalization of the reduced component. -/
def multidegree (C : ↥(divisorComponents s)) : ℤ :=
  H.frames.degreeOnCurve (D.normalization C d).holomorphic
    (fun y ↦ component_zero C ((D.normalization C d).mem y))

/-- The degree of an invertible module on a compact divisor. -/
def lineDegree : ℤ :=
  ∑ᶠ j : ↥(divisorComponents s), (D.weight j : ℤ) * D.multidegree d H j

/-- Intersection of a compact divisor with an ambient line bundle. -/
def degree (K : LineCocycle E X κ) : ℤ :=
  ∑ᶠ j : ↥(divisorComponents s), (D.weight j : ℤ) * K.degreeOnCurve (D.normalization j d).holomorphic

theorem multidegree_eq (F : DivisorFrames s A)
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {p : Y → X}
    (hp : IsCurveNormalization E C.val p) :
    D.multidegree d H C =
      F.degreeOnCurve hp.holomorphic (fun y ↦ component_zero C (hp.mem y)) := by
  unfold multidegree
  rw [DivisorFrames.degreeOnCurve_independent _ _ _ F]
  exact (D.normalization C d).divisorDegree_eq d (D.component C) hp F
    (fun _ hx ↦ component_zero C hx)

theorem multidegree_iso (G : IsDivisorLine s B) (e : A ≅ B) :
    D.multidegree d H = D.multidegree d G :=
  funext fun _ ↦ H.frames.degreeOnCurve_eq _ _ G.frames e

theorem lineDegree_iso (G : IsDivisorLine s B) (e : A ≅ B) :
    D.lineDegree d H = D.lineDegree d G := by
  simp only [lineDegree,D.multidegree_iso d H G e]

theorem multidegree_divisorModule (K : LineCocycle E X κ) :
    D.multidegree d (isDivisorLine_divisorModule K s) C =
      K.degreeOnCurve (D.normalization C d).holomorphic :=
  (isDivisorLine_divisorModule K s).frames.degreeOnCurve_divisorModule _ _

theorem lineDegree_divisorModule (K : LineCocycle E X κ) :
    D.lineDegree d (isDivisorLine_divisorModule K s) = D.degree d K := by
  simp only [lineDegree,degree,multidegree_divisorModule]

theorem degree_eq_sum (K : LineCocycle E X κ) [Fintype ↥(divisorComponents s)] :
    D.degree d K =
      ∑ j : ↥(divisorComponents s), (D.weight j : ℤ) * K.degreeOnCurve
        (D.normalization j d).holomorphic := finsum_eq_sum_of_fintype _

theorem degree_nonpos (K : LineCocycle E X κ)
    (h : ∀ j, K.degreeOnCurve (D.normalization j d).holomorphic ≤ 0) :
    D.degree d K ≤ 0 := by
  let := D.finite.fintype
  rw [D.degree_eq_sum]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h j)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
