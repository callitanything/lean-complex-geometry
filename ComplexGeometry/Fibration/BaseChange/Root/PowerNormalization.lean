module

public import ComplexGeometry.Fibration.BaseChange.Root.RootNormalization
import ComplexGeometry.Fibration.DirectImage.Frame.PuncturedBaseChange
import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.Fibration.BaseChange.Root.RootBaseChange

/-!
# Normalization of the power base change by the root cover
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The map is proper, surjective, an isomorphism of underlying spaces
off the central fiber, and gives the integral closure of each local ring. -/
def IsNormalization : Prop :=
  IsProperMap D.toBaseChange ∧ Surjective D.toBaseChange ∧
    (∃ e : {r : D.Cover // D.parameter r ≠ 0} ≃ₜ
      {p : PowerBaseChange f D.multiplicity // p.val.2 ≠ 0},
      ∀ r, (e r).val = D.toBaseChange r.val) ∧
    ∀ p : PowerBaseChange f D.multiplicity, D.NormalizesAt p.val.1 p.val.2

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem dense_of_reduced (h : D.IsReduced) : Dense {x | f x ≠ 0} := by
  apply h.dense_nonzero.mono
  intro x hx
  have he := h.eq_zero_iff x
  simpa only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff] using he.not.mp hx

variable [T2Space M] [FiniteDimensional ℂ E]

theorem isNormalization (hd : Dense {x | f x ≠ 0}) : D.IsNormalization := by
  refine ⟨D.isProperMap_toBaseChange, D.surjective_toBaseChange, D.exists_puncturedHomeomorph, ?_⟩
  intro p
  exact D.normalizesAt (mem_closure_iff_frequently.mp (hd p.val.1)) p.val.2

theorem isNormalization_of_reduced (h : D.IsReduced) : D.IsNormalization := by
  exact D.isNormalization (D.dense_of_reduced h)

end RootPresentation

end ComplexGeometry
