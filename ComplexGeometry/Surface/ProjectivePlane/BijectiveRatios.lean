module

import ComplexGeometry.Surface.ProjectivePlane.AffineRatios
public import ComplexGeometry.Surface.ProjectivePlane.Coordinates
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Surface.ProjectivePlane.SectionBasis

/-!
# Affine coordinate bijections on the three open sets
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

theorem bijOn_sectionRatios (i : Fin 3) :
    BijOn (fun x ↦ ProjectivePlane.ratios i (fun j ↦ (b j).val x))
      {x | (b i).val x ≠ 0} univ := by
  let j := i.succAbove 0
  let k := i.succAbove 1
  have ex := existsUnique_affine_equations hu hp b (i.ne_succAbove 0)
    (i.ne_succAbove 1) (other_indices_ne i)
  refine ⟨fun _ _ ↦ True.intro,?_,?_⟩
  · intro x hx y hy he
    have h₁ : (b j).val x / (b i).val x = (b j).val y / (b i).val y := congrArg Prod.fst he
    have h₂ : (b k).val x / (b i).val x = (b k).val y / (b i).val y := congrArg Prod.snd he
    exact (ex _ _).unique
      ⟨(div_eq_iff hx).mp h₁,(div_eq_iff hx).mp h₂⟩
      ⟨(div_mul_cancel₀ _ hy).symm,(div_mul_cancel₀ _ hy).symm⟩
  · rintro ⟨a,z⟩ _
    obtain ⟨x,⟨h₁,h₂⟩,_⟩ := ex a z
    have hx : (b i).val x ≠ 0 := by
      intro hz
      apply basis_values_ne_zero hu hp b x
      funext l
      change (b l).val x = 0
      rcases coordinate_cases i l with hl|hl|hl <;> subst l
      · exact hz
      · exact h₁.trans (by rw [hz,mul_zero])
      · exact h₂.trans (by rw [hz,mul_zero])
    exact ⟨x,hx,Prod.ext ((div_eq_iff hx).mpr h₁) ((div_eq_iff hx).mpr h₂)⟩

end ComplexGeometry.LineCocycle
