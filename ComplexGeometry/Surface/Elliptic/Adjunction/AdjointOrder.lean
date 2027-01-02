module

import ComplexGeometry.Fibration.VerticalDivisor.FiberAdjointFactor
import ComplexGeometry.Surface.Fibration.Divisor.FiberFactorDegree
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorFrameAlong
import ComplexGeometry.Surface.Divisor.Connected.NontrivialDivisorLine
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveRootOrder

/-!
# The normal order detected by an adjoint section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)
  {κ ν : Type*} (A : LineCocycle ℂ B κ) {K : LineCocycle E X ν}
  {n : ℕ} {f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine K)}
  (hf : ∀ x, p x = b → f.val x ≠ 0)

include hc hpr hf

theorem multiplicity_dvd_of_adjoint_frame {w : X → ℂ}
    (hw : (K.tensor D.primitiveLine).IsSectionAlong (p ⁻¹' {b}) w)
    (hn : ∃ x ∈ p ⁻¹' {b}, w x ≠ 0) :
    D.multiplicity ∣ n+1 := by
  obtain ⟨x,hx,hn⟩ := hn
  exact D.multiplicity_dvd_of_isSectionAlong hp b hpr hc
    (hw.div_fiber_factor hp b A f hf) ⟨x,hx,div_ne_zero hn (hf x hx)⟩

include d in
theorem multiplicity_dvd_of_adjoint
    (h : finrank ℂ (moduleCohomology
      (divisorModule D.primitiveSection (K.tensor D.primitiveLine)) 0) ≠ 0) :
    D.multiplicity ∣ n+1 := by
  have hn := D.fiber_primitive_numericallyConnected hp b d (hc b)
  have he := (D.primitiveDivisor.finrank_zero_iff_not_trivial d _ hn
    (D.adjoint_component_degree hp b hc d A hf)).not.mp h
  obtain ⟨w,hw,hz⟩ := exists_isSectionAlong_of_trivial_divisorModule (not_not.mp he)
  have hs : ∀ x ∈ p ⁻¹' {b}, D.primitiveSection.val x = 0 :=
    fun x hx ↦ (D.primitive_zero_iff x).mpr ((fiberDivisorSection_zero_iff hp b x).mpr hx)
  obtain ⟨x,hx⟩ := (hc b).nonempty
  exact D.multiplicity_dvd_of_adjoint_frame hp b hpr hc A hf (hw.mono hs)
    ⟨x,hx,hz x (hs x hx)⟩

include d in
theorem coefficient_of_adjoint (hn : n < D.multiplicity)
    (h : finrank ℂ (moduleCohomology
      (divisorModule D.primitiveSection (K.tensor D.primitiveLine)) 0) ≠ 0) :
    n + 1 = D.multiplicity :=
  le_antisymm hn (Nat.le_of_dvd (Nat.succ_pos _) (D.multiplicity_dvd_of_adjoint hp b hpr hc d A hf h))

end LineCocycle.IsCompactDivisor

end ComplexGeometry
