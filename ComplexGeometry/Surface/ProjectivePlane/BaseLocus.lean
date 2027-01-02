module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Surface.ProjectivePlane.SectionBasis
import ComplexGeometry.Surface.ProjectivePlane.TransversePencil

/-!
# The base loci of a pencil and a net of square one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
include hu hp

theorem existsUnique_basePoint_of_finrank_two (h : finrank ℂ H.sections = 2) :
    ∃! x : M, ∀ s : H.sections, s.val x = 0 := by
  have := H.finiteDimensional_sections
  let b := finBasisOfFinrankEq ℂ H.sections h
  have ht (c : ℂ) : b 1 ≠ c • b 0 := by
    intro hh
    have hz := congrArg (fun u ↦ b.repr u 1) hh
    simp at hz
  obtain ⟨x,hx,_⟩ := exists_unique_transverse_of_degree_one hu hp (b.ne_zero 0) ht
  have hx' : x ∈ commonZeros (b 0) (b 1) := hx.symm ▸ mem_singleton _
  refine ⟨x,fun s ↦ ?_,fun y hy ↦ ?_⟩
  · have he := b.sum_repr s
    rw [Fin.sum_univ_two] at he
    conv_lhs => rw [← he]
    change b.repr s 0 * (b 0).val x + b.repr s 1 * (b 1).val x = 0
    rw [hx'.1,hx'.2,mul_zero,mul_zero,add_zero]
  · exact mem_singleton_iff.mp (hx ▸ (show y ∈ commonZeros (b 0) (b 1) from ⟨hy _,hy _⟩))

theorem basePointFree_of_finrank_three (h : finrank ℂ H.sections = 3) :
    ∀ x : M, ∃ s : H.sections, s.val x ≠ 0 := by
  intro x
  by_contra! hv
  have := H.finiteDimensional_sections
  let b := finBasisOfFinrankEq ℂ H.sections h
  exact basis_values_ne_zero hu hp b x (funext fun j ↦ hv _)

end ComplexGeometry.LineCocycle
