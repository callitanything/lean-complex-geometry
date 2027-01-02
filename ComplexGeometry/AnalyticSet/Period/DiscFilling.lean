module

public import ComplexGeometry.AnalyticSet.Period.AnalyticExtension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The necessary period test on discs filling in the ambient manifold

The factorization through a full disc is checked on the fundamental
group, so the manifolds may be in any universe.
-/

@[expose] public section

open Function Set TopologicalSpace Metric
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

theorem fundamentalGroup_map_comp {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] (f : C(A,B)) (g : C(B,C)) (x : A)
    (a : FundamentalGroup A x) :
    FundamentalGroup.map (g.comp f) x a = FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) :=
  congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.map_comp (p := a.toPath))

variable {X : Type*} [TopologicalSpace X] {U : Opens X} {L : FirstHomology U →+ R}

/-- The image of a holomorphic disc off its center lies in the open set.
Its center may meet any part of the analytic boundary. -/
def ZeroOnFillingDiscs (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {U : Opens X} (L : FirstHomology U →+ R) : Prop :=
  ∀ (g : ℂ → X), ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,E) ∞ g (ball 0 1) → g 0 ∉ U →
    ∀ f : C(UpperDisc.disc,U), (∀ z, (f z).val = g z.val) →
    ∀ b, ∀ a : FundamentalGroup UpperDisc.disc b,
      L (hurewicz (f b) (FundamentalGroup.map f b a)).toAdd = 0

private theorem null_of_filling {g : ℂ → X} (hg : ContinuousOn g (ball 0 1))
    (f : C(UpperDisc.disc,U)) (he : ∀ z, (f z).val = g z.val)
    (b : UpperDisc.disc) (a : FundamentalGroup UpperDisc.disc b) :
    FundamentalGroup.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))
      (f b) (FundamentalGroup.map f b a) = 1 := by
  let D := ball (0 : ℂ) 1
  let : ContractibleSpace D :=
    (convex_ball _ _).contractibleSpace ⟨0,mem_ball_self one_pos⟩
  let j : C(UpperDisc.disc,D) :=
    ⟨fun z ↦ ⟨z.val,show z.val ∈ ball (0 : ℂ) 1 by
      rw [mem_ball,dist_zero_right]; exact z.property.2⟩,continuous_subtypeVal.subtype_mk _⟩
  let k : C(D,X) := ⟨fun z ↦ g z.val,continuousOn_iff_continuous_domRestrict.mp hg⟩
  let i : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  have hv : i.comp f = k.comp j := ContinuousMap.ext he
  rw [← fundamentalGroup_map_comp]
  change FundamentalGroup.map (i.comp f) b a = 1
  rw [hv,fundamentalGroup_map_comp,Subsingleton.elim (FundamentalGroup.map j b a) 1,map_one]

theorem zeroOnFillingDiscs_of_extension (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (M : FirstHomology X →+ R)
    (hM : M.comp (FirstHomology.map (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X))) = L) :
    ZeroOnFillingDiscs E L := by
  intro g hg _ f he b a
  rw [← hM,AddMonoidHom.comp_apply,hurewicz_map,null_of_filling hg.continuousOn f he b a,
    map_one]
  exact map_zero M

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]

theorem ZeroOnFillingDiscs.chartDiscs [IsManifold 𝓘(ℂ,E) ∞ X] (hd : ZeroOnFillingDiscs E L) :
    ZeroOnChartDiscs E L := by
  intro p x hx hu v j _ hm he
  let k : ℂ → E := fun t ↦ t • v + x
  have hk : ContDiff ℂ ∞ k := by unfold k; fun_prop
  refine hd ((chartAt E p).symm ∘ k)
    (contMDiffOn_chart_symm.comp hk.contMDiff.contMDiffOn ?_) ?_ j he
  · intro z hz
    change k z ∈ (chartAt E p).target
    by_cases h : z = 0
    · simpa only [k,h,zero_smul,zero_add] using hx
    · exact hm ⟨z,h,by simpa only [mem_ball,dist_zero_right] using hz⟩
  · simpa only [comp_apply,k,zero_smul,zero_add] using hu

end ComplexGeometry
