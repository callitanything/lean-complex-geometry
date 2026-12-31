module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ANNS.ChapterIII.TangentCoordinateFrames

/-!
# Tangent coordinates in the transferred atlas

The bundle in finite coordinates stores a tangent vector in the preferred
chart at its base point, as the project does. A chart change is conjugated
by the identification of the model spaces.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry TopologicalSpace IsManifold

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

theorem velocity_eq (p q x : M) (v : H n) :
    (pure E M e).velocity p q x v = e (tangentCoordChange 𝓘(ℂ,E) p q x (e.symm v)) := by
  have h : fderiv ℂ (e ∘ (chartAt E q ∘ (chartAt E p).symm) ∘ e.symm) (e (chartAt E p x)) =
      e.toContinuousLinearMap ∘L (fderiv ℂ (chartAt E q ∘ (chartAt E p).symm) (chartAt E p x)) ∘L
        e.symm.toContinuousLinearMap := by
    rw [e.comp_fderiv,e.symm.comp_right_fderiv,e.symm_apply_apply]
  have ht : tangentCoordChange 𝓘(ℂ,E) p q x =
      fderiv ℂ (chartAt E q ∘ (chartAt E p).symm) (chartAt E p x) := by
    rw [tangentCoordChange_def,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
    rfl
  rw [ht]
  exact congrArg (fun L ↦ L v) h

theorem tangent_read_self (x : M) (v : (Tangent.bundle (pure E M e)).V x) :
    (Tangent.bundle (pure E M e)).data.read x x v = v := by
  let b := pure E M e
  let := b.charted
  let := b.complex 1
  have hx : x ∈ (b.coord x).source := b.mem x
  rw [(Tangent.bundle b).data.read_apply (i := x) hx]
  change tangentCoordChange 𝓘(ℂ,H n) x x x v = v
  exact tangentCoordChange_self (I := 𝓘(ℂ,H n)) (by simp)

/-- Writing a vector from the chart at `p` gives its value in the preferred
chart at `x`. -/
theorem tangent_write (p x : M) (hp : x ∈ (chartAt E p).source) (v : H n) :
    (Tangent.bundle (pure E M e)).data.write p x v =
      e (tangentCoordChange 𝓘(ℂ,E) p x x (e.symm v)) := by
  let b := pure E M e
  have ha : x ∈ (b.coord p).source := inCoord E M e hp
  have h := Tangent.coordinate b p x ha (b.mem x) v
  rw [(Tangent.bundle b).data.transition_apply (i := x) (j := p) (b.mem x) ha,
    tangent_read_self] at h
  exact h.trans (velocity_eq E M e p x x v)

end ComplexGeometry.ANNSComparison
