module

import ComplexGeometry.Manifold.OneForm.Period.OpenPrimitive
import ComplexGeometry.Manifold.OneForm.Period.QuotientLift
import ComplexGeometry.Fibration.Stein.RankOne.CountableSlice
public import ComplexGeometry.Fibration.Stein.RankOne.ScalarSlice
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
import ComplexGeometry.Manifold.OneForm.Period.LocalLift

/-!
# Scalar slices for the period map in rank one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LatticePrimitives

open Module

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  [FiniteDimensional ℂ E] [PreconnectedSpace X] [SecondCountableTopology X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) {i : J} (hi : D.forms i ≠ 0)
  (hc : ∀ j x v w, (D.forms i).val x v * (D.forms j).val x w =
    (D.forms i).val x w * (D.forms j).val x v)

include e hi hc in
theorem exists_scalarSlice (x : X) :
    ∃ A : FiberComponentSpace.ScalarSlice E D.periodMap, x ∈ A.domain := by
  obtain ⟨V,v,hx,hv,he,hfact⟩ := exists_quotient_lift D.continuous_periodMap x
  let a (j : J) (y : X) := v y j
  let f (j : J) (y : V) := a j y.val
  have he' (y : X) (hy : y ∈ V) : ∀ᶠ z in 𝓝 y, translationProjection L (v z) = D.periodMap z :=
    (V.isOpen.eventually_mem hy).mono he
  have ha (j : J) (y : X) (hy : y ∈ V) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (a j) y :=
    D.contMDiffAt_coord (hv _ hy) (he' _ hy) j
  have hd (j : J) (y : X) (hy : y ∈ V) :
      (D.forms j).val y = mvfderiv 𝓘(ℂ,E) (a j) y :=
    D.differential_coord (hv _ hy) (he' _ hy) j
  have hf (j : J) : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f j) :=
    fun y ↦ contMDiffAt_subtype_iff.mpr (ha j y y.property)
  have hdf (j : J) (y : V) (w : E) :
      modelDifferential E ℂ (f j) y w = (D.forms j).val y.val w := by
    rw [hd j y y.property]
    exact modelDifferential_scalar_restrict (x := y) (ha j y y.property) w
  have ho : IsOpenMap (f i) := isOpenMap_of_local_primitive hi (ha i) (hd i)
  refine ⟨⟨V,fun y z hy h ↦ (hfact z y h).1.mpr hy,f i,hf i,ho,?_,?_⟩,hx⟩
  · exact fun y z h ↦ congrFun (hfact z y h).2 i
  · intro S hS y hy z hz hconst
    have h : v z.val = v y.val := by
      funext j
      refine eqOn_fiber_of_cross e (hf i) (hf j) ?_ ho hS hy hz hconst
      intro u r s
      simp only [hdf]
      exact hc j u r s
    rw [← he z z.property,← he y y.property,h]

end ComplexGeometry.LatticePrimitives
