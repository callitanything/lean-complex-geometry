module

public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Pullback.PullbackConstant
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Torsion of an adjoint pullback from a factorization along a fiber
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
  {κ ν : Type*} (A : LineCocycle ℂ B κ)
  {K : LineCocycle E X ν} {n : ℕ} {f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine K)}
  (hf : ∀ x, p x = b → f.val x ≠ 0)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {i : Y → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hb : ∀ y, p (i y) = b)

include hb

omit [T2Space B] [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [IsManifold 𝓘(ℂ) ∞ B] in
theorem trivial_over_point :
    ((A.pullback hp).pullback hi).IsTrivial := by
  rw [pullback_comp]
  exact (show ∀ (q : Y → B) (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q),
      q = (fun _ ↦ b) → (A.pullback hq).IsTrivial from by
    rintro _ _ rfl
    exact A.isTrivial_pullback_const b) _ _ (funext hb)

omit [T2Space X] in
omit [T2Space B] in
theorem primitive_pullback_power :
    (D.primitiveLine.pullback hi).picardClass ^ D.multiplicity = 1 := by
  obtain ⟨e,-⟩ := D.exists_iso_primitive_pow
  let j : (((line (point b)).pullback hp).pullback hi).Iso
      ((D.primitiveLine.pullback hi).power D.multiplicity) := e.pullback hi
  rw [← zpow_natCast,← picardClass_power,← j.picardClass_eq,picardClass_eq_one_iff]
  exact trivial_over_point hp b _ hi hb

include hf

omit [T2Space X] in
omit [T2Space B] in
theorem pullback_of_fiber_factor :
    (K.pullback hi).picardClass = (D.primitiveLine.pullback hi).picardClass ^ n := by
  let e : ((D.primitiveLine.pullback hi).power n).Iso
      (((A.pullback hp).pullback hi).homLine (K.pullback hi)) :=
    ⟨f.pullback hi,fun y ↦ hf _ (hb y)⟩
  have he := e.picardClass_eq
  rw [picardClass_power,zpow_natCast,homLine,picardClass_tensor,picardClass_dual,
    (picardClass_eq_one_iff _).mpr (trivial_over_point hp b A hi hb),inv_one,one_mul] at he
  exact he.symm

omit [T2Space X] in
omit [T2Space B] in
theorem adjoint_pullback_torsion (hm : 0 < D.multiplicity) :
    ((K.tensor D.primitiveLine).pullback hi).IsTorsion := by
  rw [isTorsion_iff_isOfFinOrder,isOfFinOrder_iff_pow_eq_one]
  refine ⟨D.multiplicity,hm,?_⟩
  rw [pullback_tensor,picardClass_tensor,D.pullback_of_fiber_factor hp b A hf hi hb,
    ← pow_succ,← pow_mul,Nat.mul_comm,pow_mul,D.primitive_pullback_power hp b hi hb,one_pow]

end LineCocycle.IsCompactDivisor

end ComplexGeometry
