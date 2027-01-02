module

import ComplexGeometry.Curve.RiemannRoch.DivisorInterpolation
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.Curve.Germ.CurveGermParameter
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Simultaneous interpolation modulo powers of curve parameters
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {ι : Type*} (L : LineCocycle ℂ B ι)
  (D : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D)

namespace CurveDivisor

theorem sectionGerm_canonicalSection (b : B) :
    sectionGerm (canonicalSection D hD) b = parameter b ^ (D b).toNat := by
  apply Subtype.ext
  change (↑((line D).coeff (distinguished D) b) : Germ (𝓝 b) ℂ) =
    (↑(curveParameter b) : Germ (𝓝 b) ℂ) ^ (D b).toNat
  rw [← Germ.coe_pow]
  apply Germ.coe_eq.mpr
  filter_upwards [(domain D b).isOpen.mem_nhds (mem_domain D b)] with y hy
  exact coeff_distinguished D hD hy

end CurveDivisor

open CurveDivisor

variable [CompactSpace B] [ConnectedSpace B]

include hD in
/-- Prescribe arbitrary germs in the preferred frames modulo the specified jets. -/
theorem LineCocycle.exists_section_mod_parameter_pow
    (hd : 2 * (curveGenus B : ℤ) - 2 + CurveDivisor.degree D < L.degree)
    (u : ∀ b : B, holomorphicGerms ℂ b) :
    ∃ t : L.sections, ∀ b, parameter b ^ (D b).toNat ∣ sectionGerm t b - u b := by
  have hf : {b | (canonicalSection D hD).val b = 0}.Finite := by
    apply D.finite_support.subset
    intro b hb
    rw [mem_ofPred_eq, canonicalSection_apply] at hb
    exact fun h ↦ one_ne_zero ((ite_eq_left h).symm.trans hb)
  have hz : Subsingleton (((line D).homLine L).cohomology 1) := by
    apply subsingleton_cohomology_one_of_degree_gt
    rw [degree_homLine, degree_divisor]
    omega
  obtain ⟨t,ht⟩ := exists_section_mod_sectionGerm L
    ((line D).dense_nonzero (canonicalSection_ne_zero D hD)) hf hz u
  exact ⟨t,fun b ↦ by rw [← sectionGerm_canonicalSection D hD b]; exact ht b⟩

end ComplexGeometry
