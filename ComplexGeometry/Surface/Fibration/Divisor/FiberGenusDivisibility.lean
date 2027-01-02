module

import ComplexGeometry.Surface.Elliptic.Equality.PrimitiveFiberGenus
import ComplexGeometry.Surface.Fibration.Divisor.FiberGenus
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# Divisibility by the fiber multiplicity and genus zero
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

variable [PreconnectedSpace X] [CompactSpace X] [CompactSpace B] [ConnectedSpace B]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hc

theorem genus_sub_one_eq :
    ((regularFiberAtlas e hp c hd).genus : ℤ) - 1 =
      D.multiplicity * (arithmeticGenus D.primitiveSection - 1) := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  rw [← D.fiber_primitive_genus hp b d (hc b).nonempty,
    arithmeticGenus_eq_finrank_fiber hp b hp.continuous.isProperMap hc d,
    finrank_divisorStructure_fiber_eq_genus hp c hc e hd b]

theorem multiplicity_dvd_genus_sub_one : (D.multiplicity : ℤ) ∣
    ((regularFiberAtlas e hp c hd).genus : ℤ) - 1 :=
  ⟨_,D.genus_sub_one_eq hp b hc e c hd⟩

include D in
theorem multiplicity_eq_one_of_genus_zero (hg : (regularFiberAtlas e hp c hd).genus = 0) :
    D.multiplicity = 1 := by
  have hv := D.multiplicity_dvd_genus_sub_one hp b hc e c hd
  rw [hg,Nat.cast_zero,zero_sub,dvd_neg,← Int.natCast_one,Int.natCast_dvd_natCast] at hv
  exact Nat.eq_one_of_dvd_one hv

theorem primitive_genus_one_of_genus_one (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    arithmeticGenus D.primitiveSection = 1 := by
  have he := D.genus_sub_one_eq hp b hc e c hd
  rw [hg,Nat.cast_one,sub_self,eq_comm,mul_eq_zero] at he
  have hn := D.multiplicity_pos (connected_fiber_support hp b (hc b)).nonempty
  omega

theorem finrank_normalPower_of_genus_one (hg : (regularFiberAtlas e hp c hd).genus = 1)
    (k : ℤ) :
    finrank ℂ (moduleCohomology (divisorModule D.primitiveSection (D.primitiveLine.power k)) 1) =
      if (D.multiplicity : ℤ) ∣ k then 1 else 0 := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have he := D.finrank_normalPower_one hp b hp.continuous.isProperMap hc d k
  rw [D.primitive_genus_one_of_genus_one hp b hc e c hd hg,sub_self,zero_add] at he
  split <;> split at he <;> first | contradiction | omega

end LineCocycle.IsCompactDivisor

end ComplexGeometry
