module

public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.LineBundle.Log.Period.RationalPullback
public import ComplexGeometry.LineBundle.Chern.RationalChern
import ComplexGeometry.LineBundle.Picard.Chern
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Minimality from the rational canonical class

The condition on the canonical bundle can be tested on every embedded
projective line. On a surface with vanishing rational canonical class
an embedded projective line can only have normal degree minus two.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {i : RiemannSphere → M}

variable [FiniteDimensional ℂ E]

theorem IsEmbeddedRationalCurve.normalDegree_unique (C : IsEmbeddedRationalCurve E i)
    (hd : finrank ℂ E = 2) {m n : ℤ} (hm : HasNormalDegree E i m)
    (hn : HasNormalDegree E i n) : m = n := by
  have he := ((C.hasNormalDegree_iff hd m).mp hm).symm.trans ((C.hasNormalDegree_iff hd n).mp hn)
  rw [← LineCocycle.picardClass_power,← LineCocycle.picardClass_power] at he
  obtain ⟨e⟩ := (LineCocycle.picardClass_eq_iff _ _).mp he
  have h := e.firstChern_eq
  rw [LineCocycle.firstChern_power,LineCocycle.firstChern_power] at h
  exact hyperplane_firstChern_injective h

end

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [FiniteDimensional ℂ E] [T2Space M] [ParacompactSpace M]
  {i : RiemannSphere → M}

theorem IsEmbeddedRationalCurve.normalDegree_eq_neg_two (C : IsEmbeddedRationalCurve E i)
    (hd : finrank ℂ E = 2) (h : (canonicalLine E M).rationalFirstChern = 0)
    {n : ℤ} (hn : HasNormalDegree E i n) : n = -2 := by
  have hh := (C.canonical_restriction_iff hd n).mp hn
  rw [← LineCocycle.picardClass_power] at hh
  obtain ⟨e⟩ := (LineCocycle.picardClass_eq_iff _ _).mp hh
  have hz := (canonicalLine E M).firstChern_pullback_sphere_of_rationalFirstChern_eq_zero
    C.holomorphic h
  rw [e.firstChern_eq,LineCocycle.firstChern_power,hyperplane_firstChern_zsmul_eq_zero_iff] at hz
  omega

theorem IsExceptionalCurveOfFirstKind.rationalFirstChern_ne_zero
    (C : IsExceptionalCurveOfFirstKind E i) (hd : finrank ℂ E = 2) :
    (canonicalLine E M).rationalFirstChern ≠ 0 := by
  intro h
  have he := C.toIsEmbeddedRationalCurve.normalDegree_eq_neg_two hd h C.normal
  norm_num at he

theorem isMinimalSurface_of_rationalFirstChern_eq_zero (hd : finrank ℂ E = 2)
    (h : (canonicalLine E M).rationalFirstChern = 0) : IsMinimalSurface E M :=
  ⟨inferInstance,hd,fun _ C ↦ C.rationalFirstChern_ne_zero hd h⟩

theorem isMinimalSurface_of_bettiNumber_eq_zero (hd : finrank ℂ E = 2)
    (h : bettiNumber M 2 = 0) : IsMinimalSurface E M :=
  isMinimalSurface_of_rationalFirstChern_eq_zero hd
    ((canonicalLine E M).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero h)

end ComplexGeometry
