module

import ComplexGeometry.Surface.MinimalModel.CanonicalNegative
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Curve.Degree.DegreeReparametrization
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.Surface.Exceptional.ExceptionalIntersection
import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Divisor.Component.NegativeRestriction
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# A test for minimality using canonical degree on smooth curves

Only smooth compact embedded curves are used. Arbitrary singular curves
are outside the scope of this criterion.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [FiniteDimensional ℂ E] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
  (hdi : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))

include he hdi in
theorem exists_exceptional_of_canonical_neg [PreconnectedSpace X]
    (hd : Module.finrank ℂ E = 2) {m : ℤ} (hm : 0 < m)
    {s : ((canonicalLine E X).power m).sections} (hs : s ≠ 0)
    (h : (canonicalLine E X).degreeOnCurve hi < 0) :
    ∃ φ : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B, IsExceptionalCurveOfFirstKind E (i ∘ φ) := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
    (by simp [Module.finrank_prod,hd])
  have C := isSmoothHypersurface_of_closedEmbedding e hi
    (hi.continuous.isClosedEmbedding he.injective) hdi
  obtain ⟨hg,_,hk⟩ := C.genus_zero_of_canonical_neg hi hdi hm hs h
  obtain ⟨φ⟩ := (curveGenus_eq_zero_iff_sphere B).mp hg
  have A : IsEmbeddedRationalCurve E (i ∘ φ.symm) := by
    refine ⟨hi.comp φ.symm.contMDiff,he.comp φ.symm.toHomeomorph.isEmbedding,?_⟩
    intro x
    rw [mfderiv_comp x ((hi _).mdifferentiableAt (by simp))
      ((φ.symm.contMDiff _).mdifferentiableAt (by simp))]
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (x := x) φ.symm (by simp)]
    exact (hdi _).comp (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨φ.symm,(A.exceptional_iff hd).mpr ?_⟩
  have hk' : (canonicalLine E X).degreeOnCurve A.holomorphic = -1 :=
    ((canonicalLine E X).degreeOnCurve_comp_equiv hi φ.symm).trans hk
  have ha := A.adjunction_degree hd
  omega

variable [CompactSpace X] [ConnectedSpace X]

include he hdi in
theorem IsMinimalSurface.canonical_nonneg (h : IsMinimalSurface E X) (hk : kodairaDimension E X ≠ ⊥) :
    0 ≤ (canonicalLine E X).degreeOnCurve hi := by
  by_contra! hn
  obtain ⟨m,hm,s,hs⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  obtain ⟨φ,H⟩ := exists_exceptional_of_canonical_neg hi he hdi h.dimension
    (Int.natCast_pos.mpr hm) hs hn
  exact h.no_exceptional _ H

theorem isMinimalSurface_iff_canonical_nonneg (hd : Module.finrank ℂ E = 2)
    (hk : kodairaDimension E X ≠ ⊥) :
    IsMinimalSurface E X ↔
      ∀ (A : Type) [TopologicalSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A]
        [T2Space A] [CompactSpace A] [ConnectedSpace A]
        (j : A → X) (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j), Topology.IsEmbedding j →
        (∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j x)) →
        0 ≤ (canonicalLine E X).degreeOnCurve hj := by
  refine ⟨fun h _ _ _ _ _ _ _ _ hj hj' hjd ↦ h.canonical_nonneg hj hj' hjd hk,
    fun h ↦ ⟨inferInstance,hd,?_⟩⟩
  intro j C
  have hn := h _ j C.holomorphic C.embedding C.immersion
  rw [C.canonical_degree hd] at hn
  omega

end ComplexGeometry
