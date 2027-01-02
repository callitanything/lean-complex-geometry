module

import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorAmbientPullback
import ComplexGeometry.Curve.Degree.DegreeReparametrization
import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree
public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullback
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackMap
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations

/-!
# Degree of a line on a divisor tested by maps of smooth curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

namespace DivisorFrames

variable (F : DivisorFrames s A)
  {C T : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T]
  [T2Space T] [CompactSpace T] [ConnectedSpace T] {p : C → M}
  (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ p) (hz : ∀ y, s.val (p y) = 0)

/-- The degree is taken on the smooth source curve. -/
def degreeOnCurve : ℤ := (F.pullback hp hz).degree

theorem degreeOnCurve_eq (G : DivisorFrames s B) (e : A ≅ B) :
    F.degreeOnCurve hp hz = G.degreeOnCurve hp hz := (F.pullbackIso hp hz G e).degree_eq

theorem degreeOnCurve_independent (G : DivisorFrames s A) :
    F.degreeOnCurve hp hz = G.degreeOnCurve hp hz :=
  F.degreeOnCurve_eq hp hz G (CategoryTheory.Iso.refl A)

theorem degreeOnCurve_comp_equiv (g : T ≃ₘ^∞⟮𝓘(ℂ),𝓘(ℂ)⟯ C) :
    F.degreeOnCurve (hp.comp g.contMDiff) (fun z ↦ hz (g z)) = F.degreeOnCurve hp hz :=
  (F.pullback hp hz).degree_pullback_equiv g

theorem degreeOnCurve_divisorModule (G : DivisorFrames s (divisorModule s K)) :
    G.degreeOnCurve hp hz = K.degreeOnCurve hp := (G.ambientIso hp hz).degree_eq.symm

end DivisorFrames

theorem nonneg_degree_of_section {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {J : LineCocycle ℂ C ι} {a : J.sections} (h : a ≠ 0) : 0 ≤ J.degree :=
  (CurveDivisor.degree_nonneg (J.zeroDivisor_nonneg h)).trans_eq (degree_zeroDivisor h)

theorem nowhere_zero_of_degree_nonpos {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    {J : LineCocycle ℂ C ι} {a : J.sections} (h : a ≠ 0) (hd : J.degree ≤ 0)
    (c : C) : a.val c ≠ 0 := by
  have he := (CurveDivisor.degree_eq_zero_iff (J.zeroDivisor_nonneg h)).mp
    ((degree_zeroDivisor h).trans (le_antisymm hd (nonneg_degree_of_section h)))
  intro hz
  have hm : c ∈ Function.support (J.zeroDivisor a h) := by
    rw [J.support_zeroDivisor]; exact hz
  simp [he] at hm

end LineCocycle

end ComplexGeometry
