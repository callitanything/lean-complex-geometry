module

import ComplexGeometry.Fibration.LinearSystem.MovePoint
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.LineBundle.Tensor.Adjoint
import ComplexGeometry.LineBundle.Tensor.Local
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree
import ComplexGeometry.LineBundle.Picard.Pullback

/-!
# An effective point-difference twist over a genus-one base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [PreconnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [ConnectedSpace B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {ι : Type*} (J : LineCocycle E X ι)
  (hv : finrank ℂ (J.cohomology 1) = 0)
  (hg : curveGenus B = 1)

include hs e hr hv hg in
/-- The point subtracted on the base is allowed to have a singular
fiber. Regularity is required only at the point being added. -/
theorem exists_point_difference_twist
    (hm : ∀ A : LineCocycle ℂ B (B × B × B), A.degree = 1 →
      0 < finrank ℂ ((A.pullback hp).tensor J).sections) :
    ∃ (c : B) (s : ((((line (point c)).homLine (line (point b))).pullback hp).tensor J).sections),
      s ≠ 0 := by
  let H := line (point b)
  let F := H.pullback hp
  let L := F.tensor J
  have h₁ : finrank ℂ ((F.homLine L).cohomology 1) = 0 := by
    rw [← (moduleCohomologyEquiv 1 (F.tensorHomInsertion J).moduleIso).finrank_eq]
    exact hv
  obtain ⟨c,hc⟩ := exists_ne b
  let P := line (point c)
  let A := P.homLine (H.tensor H)
  have hA : A.degree = 1 := by simp [A,P,H]
  obtain ⟨g⟩ := (picardClass_eq_iff ((A.pullback hp).tensor J)
    ((P.pullback hp).homLine (F.tensor L))).mp (by
      simp only [A,F,L,homLine,pullback_tensor,pullback_power,picardClass_tensor,mul_assoc])
  have ht := (hm A hA).trans_eq g.sectionsEquivComplex.finrank_eq
  obtain ⟨z,v,hn,a,ha⟩ := exists_divisible_by_fiber_of_move hp hs b e hr L h₁ hg hc ht
  let Q := line (point z)
  obtain ⟨f⟩ := (picardClass_eq_iff ((Q.pullback hp).homLine L)
    (((Q.homLine H).pullback hp).tensor J)).mp (by
      simp only [L,F,homLine,pullback_tensor,pullback_power,picardClass_tensor,mul_assoc])
  refine ⟨z,f.sectionsEquivComplex a,fun hz ↦ hn ?_⟩
  have ha₀ : a = 0 := f.sectionsEquivComplex.injective (hz.trans (map_zero _).symm)
  rw [← ha,ha₀]
  apply Subtype.ext
  funext x
  exact zero_mul _

end ComplexGeometry.LineCocycle
