module

import ComplexGeometry.LineBundle.Euler.TensorAdditivity
public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Tensor.Iso

/-!
# Isomorphisms, powers and differences of Euler classes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

open TauCeti

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

theorem IsTrivial.eulerClass_eq_zero (h : L.IsTrivial) : L.eulerClass = 0 := by
  obtain ⟨s,hs⟩ := h
  exact complexEulerClass_eq_zero_of_forall_ne_zero ℂ L.bundleCore.Fiber
    (r := 0) (Module.finrank_self ℂ) (s := L.sectionsEquiv s)
      (L.sectionsEquiv s).contMDiff.continuous hs

theorem Iso.eulerClass_eq (u : L.Iso K) : L.eulerClass = K.eulerClass := by
  have h : (L.homLine K).IsTrivial := ⟨u.hom,u.ne_zero⟩
  have h' : (L.homLine L).IsTrivial := ⟨(Iso.refl L).hom,(Iso.refl L).ne_zero⟩
  have he := h'.eulerClass_eq_zero.trans h.eulerClass_eq_zero.symm
  rw [homLine,homLine,eulerClass_tensor,eulerClass_tensor] at he
  exact add_left_cancel he

theorem eulerClass_eq_of_picardClass (h : L.picardClass = K.picardClass) :
    L.eulerClass = K.eulerClass :=
  ((L.picardClass_eq_iff K).mp h).some.eulerClass_eq

theorem eulerClass_power (L : LineCocycle E X ι) (n : ℤ) :
    (L.power n).eulerClass = n • L.eulerClass := by
  let G : ℤ →+ (TopCat.of X).singularCohomology Singular.integerCoefficients.{0}
      ℤ Singular.integerCoefficients.{0} 2 :=
    { toFun := fun k ↦ (L.power k).eulerClass
      map_zero' := L.isTrivial_zero.eulerClass_eq_zero
      map_add' := fun k l ↦ (L.powerAddIso k l).eulerClass_eq.symm.trans (eulerClass_tensor _ _) }
  have h := map_zsmul G n (1 : ℤ)
  rw [zsmul_eq_mul,Int.cast_id,mul_one] at h
  change (L.power n).eulerClass = n • (L.power 1).eulerClass at h
  rwa [power_one] at h

theorem eulerClass_homLine (L : LineCocycle E X ι) (K : LineCocycle E X κ) :
    (L.homLine K).eulerClass = K.eulerClass - L.eulerClass := by
  rw [homLine,eulerClass_tensor,eulerClass_power]
  simp [sub_eq_add_neg,add_comm]

end LineCocycle

end ComplexGeometry
