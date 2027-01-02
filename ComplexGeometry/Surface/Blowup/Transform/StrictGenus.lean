module

import ComplexGeometry.Surface.Blowup.Transform.TransformDifference
import ComplexGeometry.Surface.Blowup.Numerical.AdjunctionTransform
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Blowup.Numerical.RiemannRoch
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection

/-!
# Euler characteristic of a divisor under strict transform
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} {L : LineCocycle E X ι} (s : L.sections) (hs : L.multiplicityAt s a ≠ ⊤)

omit [CompactSpace X] in
theorem dense_ne_zero_strictTransform (h : Dense {x | s.val x ≠ 0}) :
    Dense {p | (strictTransform e a s hs).val p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro W hW hw
  obtain ⟨_,hp,y,hy,rfl⟩ := (dense_image_lift e a).inter_open_nonempty W hW hw
  have ht := (contMDiffAt_lift e a hy).continuousAt.preimage_mem_nhds (hW.mem_nhds hp)
  obtain ⟨z,hz,hn⟩ := mem_closure_iff_nhds.mp (h y) _ ht
  refine ⟨lift e a z,hz,fun he ↦ hn ?_⟩
  change s.val (blowdown e a (lift e a z)) = 0
  rw [← strictTransform_mul e a s hs,he,zero_mul]

/-- The same correction holds for any auxiliary line pulled back from
the surface. The divisor may be singular or nonreduced. -/
theorem moduleEulerChar_strictTransform (K : LineCocycle E X κ)
    (hd : Dense {x | s.val x ≠ 0}) :
    2 * moduleEulerChar (divisorModule (strictTransform e a s hs)
      (K.pullback (contMDiff_blowdown e a))) =
      2 * moduleEulerChar (divisorModule s K) +
        (L.multiplicityAt s a).toNat * (((L.multiplicityAt s a).toNat : ℤ) - 1) := by
  let h := finrank_eq_two e
  let p := contMDiff_blowdown e a
  have he := (strictTransformLine e a s).riemannRochDifference_sub_homLine h (K.pullback p)
  have hl := L.riemannRochDifference_sub_homLine h K
  unfold strictTransformLine at he
  rw [riemannRochDifference_pullback,riemannRochDifference_homLine_transformLine,
    intersectionNumber_pullback_transformLine] at he
  have ha := adjunction_strictTransformLine e a s
  unfold strictTransformLine at ha
  rw [moduleEulerChar_divisorModule _ (dense_ne_zero_strictTransform e a s hs hd),
    moduleEulerChar_divisorModule _ hd]
  unfold strictTransformLine
  omega

theorem arithmeticGenus_strictTransform (hd : Dense {x | s.val x ≠ 0}) :
    2 * arithmeticGenus (strictTransform e a s hs) = 2 * arithmeticGenus s -
      (L.multiplicityAt s a).toNat * (((L.multiplicityAt s a).toNat : ℤ) - 1) := by
  have he := moduleEulerChar_strictTransform e a s hs (trivial E X) hd
  change 2 * moduleEulerChar (divisorStructureModule (strictTransform e a s hs)) =
    2 * moduleEulerChar (divisorStructureModule s) + _ at he
  unfold arithmeticGenus
  omega

end PointBlowup

end ComplexGeometry
