module

public import ComplexGeometry.Surface.ProjectivePlane.SectionMap
public import ComplexGeometry.LineBundle.Bundle

/-!
# Recognition of the projective plane by a net of square one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι}

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (b : Basis (Fin 3) ℂ H.sections)

include hu hp

theorem affine_planeEquiv (i : Fin 3) (x : M) :
    affine i (planeEquiv hu hp b x) = ratios i (fun j ↦ (b j).val x) := by
  rw [planeEquiv_apply,affine_mk]

theorem planeEquiv_symm_affine (i : Fin 3) (z : ℂ × ℂ) :
    let x := (planeEquiv hu hp b).symm ((affine i).symm z)
    (b i).val x ≠ 0 ∧ ratios i (fun j ↦ (b j).val x) = z := by
  let e := planeEquiv hu hp b
  let x := e.symm ((affine i).symm z)
  have he : e x = (affine i).symm z := e.apply_symm_apply _
  have hz : z ∈ (affine i).target := by simp
  refine ⟨(threeSectionMap_mem_affine b (basis_values_ne_zero hu hp b) i x).mp ?_,?_⟩
  · change e x ∈ (affine i).source
    rw [he]
    exact (affine i).map_target hz
  · exact (affine_planeEquiv hu hp b i x).symm.trans
      ((congrArg (affine i) he).trans ((affine i).right_inv hz))

/-- A line bundle of square one and positive degree on every curve
identifies the surface with the complex projective plane if its section
space has dimension three. -/
theorem nonempty_planeEquiv_of_square_one (h : finrank ℂ H.sections = 3) :
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) := by
  have := H.finiteDimensional_sections
  exact ⟨planeEquiv hu hp (finBasisOfFinrankEq ℂ H.sections h)⟩

end ComplexGeometry.LineCocycle
