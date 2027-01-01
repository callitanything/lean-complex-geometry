module

public import ComplexGeometry.Surface.Classification.Table.PlaneOrRuling
public import ComplexGeometry.Surface.Classification.Table.EulerCharacteristic
public import ComplexGeometry.Surface.MinimalModel.Cohomology

/-!
# The rational row with the length of the contraction sequence
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module TauCeti

open scoped ProjectivePlane RiemannSphere ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

theorem numbers_of_plane_or_rational_model
    (h : Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 ∧
      (((bettiNumber X 2).toNat = 1 + M.steps ∧
        canonicalSquare X M.finrank = 9 - (M.steps : ℤ) ∧ eulerChar X = 3 + (M.steps : ℤ)) ∨
       ((bettiNumber X 2).toNat = 2 + M.steps ∧
        canonicalSquare X M.finrank = 8 - (M.steps : ℤ) ∧ eulerChar X = 4 + (M.steps : ℤ))) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  obtain ⟨hχ,h₀⟩ := numbers_of_plane_or_rational_ruling M.finrank h
  refine ⟨M.structureEulerChar_eq.trans hχ,?_⟩
  rw [M.steps_eq, ← topologicalEulerChar_eq_eulerChar X, M.eulerChar_eq,
    topologicalEulerChar_eq_eulerChar M.Space]
  rcases h₀ with ⟨hb,hk,he⟩|⟨hb,hk,he⟩
  · rw [hb,he]
    rw [M.canonicalSquare_eq] at hk
    exact .inl ⟨by norm_num,by omega,rfl⟩
  · rw [hb,he]
    rw [M.canonicalSquare_eq] at hk
    exact .inr ⟨by norm_num,by omega,rfl⟩

theorem canonicalSquare_add_eulerChar_of_plane_or_rational_model
    (h : Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨hχ,hn⟩ := M.numbers_of_plane_or_rational_model h
  change canonicalSquare X M.finrank + eulerChar X = _
  rw [hχ]
  rcases hn with ⟨-,hk,he⟩|⟨-,hk,he⟩ <;> rw [hk,he] <;> ring

end ComplexGeometry.MinimalModel
