module

import ComplexGeometry.Surface.Inoue.Upper.Coefficient
import ComplexGeometry.Manifold.Function.RealMaximum
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Topology.Covering.Quotient

/-!
# A holomorphic function with translation monodromy over a compact base
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem eq_of_rank_one_translation {X Y E G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [ConnectedSpace X] [CompactSpace Y] [Group G] [MulAction G X] {p : X → Y}
    (hp : IsQuotientCoveringMap p G)
    (hr : Cardinal.toENat (Module.rank ℝ (RealCharacters G)) = 1)
    {f : X → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f)
    (he : ∀ g : G, ∃ c : ℂ, ∀ x, f (g • x) = f x + c) (x y : X) :
    f x = f y := by
  classical
  have htrans (g : G) (z : X) : f (g • z) = f z + (f (g • x) - f x) := by
    obtain ⟨c, hc⟩ := he g
    rw [hc z, hc x]
    abel
  let χ : Additive G →+ ℂ :=
    { toFun := fun g ↦ f (g.toMul • x) - f x
      map_zero' := by simp
      map_add' := by
        intro g h
        change f ((g.toMul * h.toMul) • x) - f x = _
        rw [mul_smul, htrans]
        abel }
  let α : RealCharacters G := Complex.reCLM.toLinearMap.toAddMonoidHom.comp χ
  let β : RealCharacters G := Complex.imCLM.toLinearMap.toAddMonoidHom.comp χ
  have hrank : Module.rank ℝ (RealCharacters G) ≤ 1 := (Cardinal.toENat_le_one).mp hr.le
  obtain ⟨v, hv⟩ := (rank_le_one_iff).mp hrank
  obtain ⟨a, ha⟩ := hv α
  obtain ⟨b, hb⟩ := hv β
  have hex : ∃ c : ℂ, c ≠ 0 ∧ ∀ g : G, (c * (f (g • x) - f x)).re = 0 := by
    by_cases hα : α = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      intro g
      have hh := congrArg (fun z : RealCharacters G ↦ z (Additive.ofMul g)) hα
      simpa [α, χ] using hh
    · have ha0 : a ≠ 0 := by
        intro ha0
        apply hα
        rw [← ha, ha0, zero_smul]
      let r := b / a
      refine ⟨(r : ℂ) + Complex.I, ?_, ?_⟩
      · intro h
        have hh := congrArg Complex.im h
        simp at hh
      · intro g
        have ha' := congrArg (fun z : RealCharacters G ↦ z (Additive.ofMul g)) ha
        have hb' := congrArg (fun z : RealCharacters G ↦ z (Additive.ofMul g)) hb
        change a * v (Additive.ofMul g) = (f (g • x) - f x).re at ha'
        change b * v (Additive.ofMul g) = (f (g • x) - f x).im at hb'
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, zero_add, one_mul]
        dsimp [r]
        simp only [Complex.sub_re, Complex.sub_im] at ha' hb'
        rw [← ha', ← hb']
        field_simp
        ring
  obtain ⟨c, hc, hcinv⟩ := hex
  let F : X → ℂ := fun z ↦ c * f z
  let u : X → ℝ := fun z ↦ (F z).re
  have hu : Continuous u := Complex.continuous_re.comp (continuous_const.mul hf.continuous)
  have huinv (g : G) (z : X) : u (g • z) = u z := by
    change (c * f (g • z)).re = (c * f z).re
    rw [htrans, mul_add, Complex.add_re, hcinv, add_zero]
  have hcompact : IsCompact (range u) := isCompact_range_of_invariant hp hu huinv
  obtain ⟨w, hw, hwmax⟩ := hcompact.exists_isMaxOn ⟨u x, x, rfl⟩ continuous_id.continuousOn
  obtain ⟨z, hz⟩ := hw
  have hmax (z' : X) : (F z').re ≤ (F z).re := by
    change u z' ≤ u z
    rw [hz]
    exact hwmax (mem_range_self z')
  have hF : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) F := by
    intro z'
    exact mdifferentiableAt_const.mul ((hf.mdifferentiable (by simp)) z')
  have heq := eq_of_real_part_max hF z hmax
  exact mul_left_cancel₀ hc ((heq x).symm.trans (heq y))

end ComplexGeometry
