module

import ComplexGeometry.Surface.Fibration.Divisor.FiberSupportGenus
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Divisor.Degree.CompactProperIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-!
# Degrees of a line with a vertical factorization along the fiber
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

include hc hf

omit [T2Space B] in
theorem degree_of_factor_on_fiber {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
    (H : IsCompactDivisor s) (hs : ∀ x, s.val x = 0 → p x = b) :
    H.degree d K = 0 := by
  have he : commonZeros s f = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ hf x (hs x hx.1) hx.2
  have hh := (H.degree_eq_zero_iff d (he ▸ finite_empty)).mpr he
  rwa [degree_homLine,degree_homLine,degree_power,D.degree_primitive_of_vertical hp b hc d H hs,
    H.degree_pullback_of_constant hp b A d hs,mul_zero,sub_zero,sub_zero] at hh

omit [T2Space B] in
theorem adjoint_component_degree
    (j : ↥(divisorComponents D.primitiveSection)) :
    (D.primitiveDivisor.componentDivisor j).degree d (K.tensor D.primitiveLine) = 0 := by
  have hs : ∀ x, (D.primitiveDivisor.component j).reducedSection.val x = 0 → p x = b :=
    fun x hx ↦ (fiberDivisorSection_zero_iff hp b x).mp ((D.primitive_zero_iff x).mp
      (component_zero j (((D.primitiveDivisor.component j).isReduced_reducedSection.eq_zero_iff x).mp hx)))
  rw [degree_tensor,D.degree_of_factor_on_fiber hp b hc d A hf _ hs,
    D.degree_primitive_of_vertical hp b hc d _ hs,add_zero]

end LineCocycle.IsCompactDivisor

end ComplexGeometry
