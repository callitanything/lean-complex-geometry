module

public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Surface.Period.Potential.LocalSplitting
import ComplexGeometry.Surface.Period.Potential.Gluing

/-!
# Potentials given by squared norms of local holomorphic functions
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Function Set
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology ContDiff Manifold
open ComplexGeometry

namespace ComplexGeometry.SurfaceAnalysis
namespace Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type} {U : ι → Opens M}

set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

local notation "J" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℝ,ℂ)
variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}

def sqHalf (g : M → ℂ) : M → ℝ := fun x ↦ ‖g x‖ ^ 2 / 2

theorem smooth_sqHalf {g : M → ℂ} {x : M} (hg : ContMDiffAt J C ∞ g x) :
    ContMDiffAt J 𝓘(ℝ) ∞ (sqHalf g) x := by
  have hr : ContMDiffAt J 𝓘(ℝ) ∞ (Complex.re ∘ g) x :=
    Complex.reCLM.contMDiff.contMDiffAt.comp x hg
  have hi : ContMDiffAt J 𝓘(ℝ) ∞ (Complex.im ∘ g) x :=
    Complex.imCLM.contMDiff.contMDiffAt.comp x hg
  have h : sqHalf g = fun y ↦
      (((Complex.re ∘ g) y) ^ 2 + ((Complex.im ∘ g) y) ^ 2) * ((2 : ℝ)⁻¹) := by
    funext y
    simp only [sqHalf,comp_apply,div_eq_mul_inv,Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [h]
  exact ((hr.pow 2).add (hi.pow 2)).mul contMDiffAt_const

structure SquareData (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (U : M → Opens M) where
  G : M → M → ℂ
  holo : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (G i) x
  jump : ∀ i j x, x ∈ U i → x ∈ U j →
    ∀ᶠ y in 𝓝 x, G j y - G i y = G j x - G i x

theorem square_data [IsManifold 𝓘(ℂ,E) ∞ M] (h : HasSquareImaginaryDifference z) :
    ∃ S : SquareData E U, ∀ i j x, x ∈ U i → x ∈ U j →
      sqHalf (S.G j) x - sqHalf (S.G i) x = (value z i j x).im := by
  obtain ⟨G,hG⟩ := h
  choose g hg he using fun i ↦ local_extension (U i) (G i)
  have h₁ (i j x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
      ∀ᶠ y in 𝓝 x, g j y - g i y = g j x - g i x := by
    let W : Opens M := U i ⊓ U j
    have ha : W ≤ U i := inf_le_left
    have hb : W ≤ U j := inf_le_right
    let v : W := ⟨x,hi,hj⟩
    have hh := (hG W i j ha hb).1.eventually_eq v
    change ∀ᶠ y in 𝓝 (v.val), g j y - g i y = g j v - g i v
    rw [← W.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq v, eventually_map]
    filter_upwards [hh] with y hy
    rw [show g i y = _ from he i ⟨_,ha y.property⟩,
      show g j y = _ from he j ⟨_,hb y.property⟩,
      show g i v = _ from he i ⟨_,ha v.property⟩,
      show g j v = _ from he j ⟨_,hb v.property⟩]
    exact hy
  refine ⟨⟨g,hg,h₁⟩,?_⟩
  intro i j x hi hj
  let W : Opens M := U i ⊓ U j
  have ha : W ≤ U i := inf_le_left
  have hb : W ≤ U j := inf_le_right
  let v : W := ⟨x,hi,hj⟩
  have hh := (hG W i j ha hb).2 v
  change ‖g j v‖ ^ 2 / 2 - ‖g i v‖ ^ 2 / 2 = (value z i j v).im
  rw [show g i v = _ from he i ⟨_,ha v.property⟩,show g j v = _ from he j ⟨_,hb v.property⟩,
    value_eq z i j ha hb v]
  exact hh.symm

end Potentials
end ComplexGeometry.SurfaceAnalysis
