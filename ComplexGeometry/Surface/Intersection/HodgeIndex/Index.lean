module

import ComplexGeometry.Surface.Intersection.HodgeIndex.Form
import ComplexGeometry.Algebra.QuadraticForm.Signature
public import ComplexGeometry.Manifold.Hermitian.RealHodge
public import ComplexGeometry.Surface.Intersection.Pairing.DeRham
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The Hodge index theorem

On a compact Hausdorff connected Kähler surface the intersection form on the real classes of type `(1, 1)` is
nondegenerate of signature `(1, h^{1,1} - 1)`.
-/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open TauCeti Module HermitianMetric
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
  (hE : finrank ℂ E = 2)

variable (X) in
/-- The intersection form on the real classes of type `(1, 1)`. -/
@[expose] def oneOneIntersectionForm : LinearMap.BilinForm ℝ (realHodgePiece E X 2 1) :=
  (deRhamIntersectionForm X hE).domRestrict₁₂ _ _

/-- **The Hodge index theorem.** The intersection form of a compact connected Hausdorff Kähler
surface on the real classes of type `(1, 1)` has signature `(1, h^{1,1} - 1)`. -/
theorem hodge_index [ConnectedSpace X] (hK : ∃ g : HermitianMetric E X, g.IsKahler) :
    sigPos (oneOneIntersectionForm X hE).toQuadraticMap = 1 ∧
      sigNeg (oneOneIntersectionForm X hE).toQuadraticMap + 1 = hodgeNumber E X 1 1 := by
  obtain ⟨g, hg⟩ := hK
  have := finite_realHodgePiece (E := E) (M := X) 2 1
  rw [← finrank_realHodgePiece ⟨g, hg⟩ (show 1 + 1 = 2 from rfl)]
  refine signature_of_neg_on_orthogonal (oneOneIntersectionForm X hE)
    (v := ⟨hg.realClass, realClass_mem_realHodgePiece hg⟩)
    (intersectionForm_realClass_pos hE hg) fun a ho hne ↦ ?_
  exact intersectionForm_neg hE hg a.property ho fun h ↦ hne (Subtype.ext h)

/-- The index theorem for an arbitrary class of positive square on a compact connected
Hausdorff Kähler surface. If a real class `b` of type `(1, 1)` has positive square, the intersection
form is negative on the nonzero real classes of type `(1, 1)` orthogonal to `b`. -/
theorem intersectionForm_neg_of_orthogonal [ConnectedSpace X]
    (hK : ∃ g : HermitianMetric E X, g.IsKahler) {a b : deRhamCohomology 𝓘(ℝ, E) X 2}
    (ha : a ∈ realHodgePiece E X 2 1) (hb : b ∈ realHodgePiece E X 2 1)
    (hb₀ : 0 < deRhamIntersectionForm X hE b b)
    (ho : deRhamIntersectionForm X hE a b = 0) (hne : a ≠ 0) :
    deRhamIntersectionForm X hE a a < 0 := by
  obtain ⟨g, hg⟩ := hK
  let Q := deRhamIntersectionForm X hE
  let s := Q b hg.realClass
  let t := Q a hg.realClass
  by_contra! h
  have hs : s ≠ 0 := fun hs ↦ by
    have hb₁ : b ≠ 0 := by
      rintro rfl
      simp at hb₀
    exact absurd (intersectionForm_neg hE hg hb hs hb₁) hb₀.le.not_gt
  have hc : Q (s • a - t • b) hg.realClass = 0 := by
    rw [LinearMap.map_sub, LinearMap.map_smul, LinearMap.map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply]
    exact sub_eq_zero.mpr (mul_comm s t)
  have hq : Q (s • a - t • b) (s • a - t • b) = s ^ 2 * Q a a + t ^ 2 * Q b b := by
    have hba : Q b a = 0 := (deRhamIntersectionForm_comm hE b a).trans ho
    have hab : Q a b = 0 := ho
    simp only [LinearMap.map_sub, LinearMap.map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hab, hba]
    ring
  have hn : 0 ≤ Q (s • a - t • b) (s • a - t • b) := by
    rw [hq]
    exact add_nonneg (mul_nonneg (sq_nonneg s) h) (mul_nonneg (sq_nonneg t) hb₀.le)
  by_cases hz : s • a - t • b = 0
  · have h₀ : Q (s • a - t • b) b = 0 := by rw [hz, LinearMap.map_zero, LinearMap.zero_apply]
    rw [LinearMap.map_sub, LinearMap.map_smul, LinearMap.map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, show Q a b = 0 from ho, smul_zero, zero_sub,
      neg_eq_zero] at h₀
    have ht : t = 0 := (smul_eq_zero.mp h₀).resolve_right hb₀.ne'
    rw [ht, zero_smul, sub_zero] at hz
    exact hne ((smul_eq_zero.mp hz).resolve_left hs)
  · exact absurd (intersectionForm_neg hE hg
      (Submodule.sub_mem _ (Submodule.smul_mem _ s ha) (Submodule.smul_mem _ t hb)) hc hz)
      hn.not_gt

end ComplexGeometry
