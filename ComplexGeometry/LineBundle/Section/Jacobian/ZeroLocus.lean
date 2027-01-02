module

import ComplexGeometry.LineBundle.Section.Jacobian.Ratio
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
import ComplexGeometry.Algebra.AlternatingForm.PlaneWedgeRank
public import ComplexGeometry.LineBundle.Section.Jacobian.Section

/-!
# The Jacobian on the base locus and on the third divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}

theorem sectionDifferential_neg (s : H.sections) (x : M) :
    sectionDifferential (-s) x = -sectionDifferential s x := by
  have he : H.coeff (-s : H.sections).val (H.indexAt x) = -H.coeff s.val (H.indexAt x) := by
    funext y
    exact mul_neg _ _
  have hf := H.mem_sections_iff_at_index.mp s.property x
  unfold sectionDifferential
  rw [he]
  exact congrArg ContinuousLinearMap.toLinearMap
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (k : Basis (Fin 2) ℂ E) {s t : H.sections} {u : (H.power n).sections}

theorem weightedJacobian_ne_of_transverse (hn : 0 < n)
    (hs : s.val x = 0) (ht : t.val x = 0) (hu : u.val x ≠ 0)
    (hi : Injective ((sectionDifferential s x).prod (sectionDifferential t x))) :
    (weightedJacobian k s t u).val x ≠ 0 := by
  rw [weightedJacobian_basePoint k s t u hs ht]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hn.ne') hu) ((planeWedge_ne_zero_iff k).mpr hi)

theorem weightedJacobian_of_third_zero (s t : H.sections) (hu : u.val x = 0) :
    (weightedJacobian k s t u).val x =
      planeWedge k (sectionBracket s t x) (sectionDifferential u x) := by
  rw [weightedJacobian_apply]
  simp only [weightedWedge,hu,sectionBracket,planeWedge,sectionDifferential,
    LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  ring

end ComplexGeometry.LineCocycle
