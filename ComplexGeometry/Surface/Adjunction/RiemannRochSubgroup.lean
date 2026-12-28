module

public import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Classes preserving the surface Riemann–Roch difference under every twist
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} {ι κ τ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  (L : LineCocycle E X ι) (K : LineCocycle E X κ)

namespace PicardGroup

/-- Translation invariance is stable under multiplication and inversion.
This lets one take differences of divisors and change the auxiliary line. -/
def riemannRochSubgroup : Subgroup (PicardGroup E X) where
  carrier := {d | ∀ a, riemannRochDifference h (d⁻¹ * a) = riemannRochDifference h a}
  one_mem' := by
    intro a
    rw [inv_one,one_mul]
  mul_mem' := by
    intro d f hd hf a
    rw [mul_inv_rev,mul_assoc,hf,hd]
  inv_mem' := by
    intro d hd a
    exact (hd (d⁻¹⁻¹ * a)).symm.trans (by rw [← mul_assoc, mul_inv_cancel,one_mul])

theorem riemannRochDifference_eq_zero_of_mem {d : PicardGroup E X}
    (hd : d ∈ riemannRochSubgroup h) : riemannRochDifference h d = 0 := by
  have he := (show ∀ a, riemannRochDifference h (d⁻¹ * a) = riemannRochDifference h a from hd) d
  rw [inv_mul_cancel,riemannRochDifference_one] at he
  exact he.symm

end PicardGroup

namespace LineCocycle

theorem riemannRochDifference_homLine
    (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup h) :
    (L.homLine K).riemannRochDifference h = K.riemannRochDifference h := by
  rw [← PicardGroup.riemannRochDifference_picardClass, homLine, picardClass_tensor,
    picardClass_dual, ← PicardGroup.riemannRochDifference_picardClass h K]
  exact hd _

theorem mem_riemannRochSubgroup_iff :
    L.picardClass ∈ PicardGroup.riemannRochSubgroup h ↔
      ∀ A : LineCocycle E X X, (L.homLine A).riemannRochDifference h =
        A.riemannRochDifference h := by
  refine ⟨fun hd A ↦ L.riemannRochDifference_homLine h A hd, ?_⟩
  intro hh a
  obtain ⟨A,rfl⟩ := PicardGroup.exists_presentation a
  rw [← picardClass_dual, ← picardClass_tensor,
    PicardGroup.riemannRochDifference_picardClass, PicardGroup.riemannRochDifference_picardClass]
  exact hh A

theorem surfaceRiemannRoch_of_mem (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup h) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber h L - (canonicalLine E X).intersectionNumber h L := by
  have hh := PicardGroup.riemannRochDifference_eq_zero_of_mem h hd
  rw [PicardGroup.riemannRochDifference_picardClass,riemannRochDifference,sub_eq_zero] at hh
  exact hh

end LineCocycle

end ComplexGeometry
