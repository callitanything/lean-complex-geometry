module

import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
import ComplexGeometry.Manifold.Modification.Comparison
import ComplexGeometry.Surface.Intersection.Pairing.ModificationIntersection
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownLength

/-!
# The canonical square and the number of point contractions
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [hx : CompactSpace X] (hd : finrank ℂ E = 2)

variable (X) in
/-- The self-intersection of the canonical line of a compact Hausdorff complex surface. The model
and surface are in `Type` as in the underlying intersection pairing. -/
@[expose] def canonicalSquare : ℤ := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hd
  exact (canonicalLine E X).intersectionNumber hd (canonicalLine E X)

/-- On a compact Hausdorff complex surface, the canonical square is the self-intersection of
its canonical line. The model and surface are in `Type` as in the intersection pairing. -/
theorem canonicalSquare_eq_intersectionNumber [FiniteDimensional ℂ E] :
    canonicalSquare X hd = (canonicalLine E X).intersectionNumber hd (canonicalLine E X) := rfl

variable [FiniteDimensional ℂ E] [hy : CompactSpace Y] {p : X → Y}

theorem canonicalSquare_eq_of_equiv (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) :
    canonicalSquare X hd = canonicalSquare Y hd := by
  have h := jacobianIso φ.isLocalDiffeomorph
  rw [canonicalSquare,canonicalSquare,← h.intersectionNumber_left,← h.intersectionNumber_right]
  exact (IsModificationOffFinite.of_equiv φ).intersectionNumber_pullback hd _ _

omit [FiniteDimensional ℂ E] in
/-- For a point blow-down between compact Hausdorff complex surfaces, the canonical square
of the source is one less than that of the target. The model and both surfaces are in
`Type`, as required by `canonicalSquare`. -/
theorem IsPointBlowdown.canonicalSquare_eq (hp : IsPointBlowdown E p) :
    canonicalSquare X hd = canonicalSquare Y hd - 1 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hd
  obtain ⟨e,a,φ,_⟩ := hp
  rw [canonicalSquare_eq_of_equiv hd φ]
  exact PointBlowup.canonical_square e a

theorem IsBlowdownSequence.canonicalSquare_eq {n : ℕ} (h : IsBlowdownSequence E n p) :
    canonicalSquare X hd = canonicalSquare Y hd - n := by
  induction h generalizing hx hy with
  | equiv φ => simpa using canonicalSquare_eq_of_equiv hd φ
  | step hp _ ih =>
    have hm := hp.isModificationOffFinite
    let := hm.surjective.compactSpace hm.holomorphic.continuous
    rw [hp.canonicalSquare_eq hd,ih,Nat.cast_succ]
    ring

theorem IsBlowdownSequence.canonicalSquare_add_bettiNumber {n : ℕ} (h : IsBlowdownSequence E n p) :
    canonicalSquare X hd + (bettiNumber X 2).toNat =
      canonicalSquare Y hd + (bettiNumber Y 2).toNat := by
  rw [h.canonicalSquare_eq hd,h.length_eq,Nat.cast_add]
  ring

end ComplexGeometry
