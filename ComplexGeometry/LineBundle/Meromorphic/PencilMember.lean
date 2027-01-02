module

public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Curve.Sphere.Basic

/-!
# Individual members of a nonconstant pencil
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace LineCocycle

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  (s t : L.sections) (h : commonZeros s t = ∅) {x : M}

theorem nonconstant_pencilMap (ht : t ≠ 0) (hn : ∀ c : ℂ, s ≠ c • t) :
    ∃ x y, pencilMap s t h x ≠ pencilMap s t h y := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (show t.val ≠ 0 from fun he ↦ ht (Subtype.ext he))
  by_contra! he
  apply hn (s.val x / t.val x)
  apply Subtype.ext
  funext y
  apply (pencilMap_eq_coe_iff s t h _).mp
  exact (he y x).trans (pencilMap_finite s t h hx)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  [CompactSpace M] [PreconnectedSpace M]

theorem surjective_pencilMap (ht : t ≠ 0) (hn : ∀ c : ℂ, s ≠ c • t) :
    Surjective (pencilMap s t h) :=
  surjective_of_proper_nonconstant_to_curve (contMDiff_pencilMap s t h)
    (contMDiff_pencilMap s t h).continuous.isProperMap (nonconstant_pencilMap s t h ht hn)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [PreconnectedSpace M] in
/-- The fiber at infinity also admits an equation whose companion does
not vanish anywhere on it. -/
theorem exists_pencil_member (ht : t ≠ 0) (hn : ∀ c : ℂ, s ≠ c • t) (b : RiemannSphere) :
    ∃ u v : L.sections, u ≠ 0 ∧ ∀ x, pencilMap s t h x = b → u.val x = 0 ∧ v.val x ≠ 0 := by
  induction b using OnePoint.rec with
  | infty =>
    refine ⟨t, s, ht, fun x hx ↦ ?_⟩
    have hz := (pencilMap_eq_infinity_iff s t h).mp hx
    exact ⟨hz, numerator_ne_zero_of_denominator_zero s t h hz⟩
  | coe c =>
    refine ⟨s - c • t, t, sub_ne_zero.mpr (hn c), fun x hx ↦ ?_⟩
    refine ⟨sub_eq_zero.mpr ((pencilMap_eq_coe_iff s t h c).mp hx), ?_⟩
    intro hz
    exact OnePoint.coe_ne_infty c (hx.symm.trans ((pencilMap_eq_infinity_iff s t h).mpr hz))

end LineCocycle

end ComplexGeometry
