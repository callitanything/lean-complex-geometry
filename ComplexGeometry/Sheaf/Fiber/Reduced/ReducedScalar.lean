module

public import ComplexGeometry.Sheaf.Function.HolomorphicAtlas
public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage

/-!
# A function from the base vanishing at the fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open Oka Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert

namespace ComplexGeometry

open DirectImage

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

attribute [local instance] push_leftExact push_additive enough has_ext

variable {U : Opens N} (b : N) (hb : b ∈ U)
  {r : HolomorphicFunction F U} (hr : r ⟨b, hb⟩ = 0)

include hr in
theorem reducedRestriction_smul_eq_zero
    (V : Opens M) (e : V ≤ pre (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))) U)
    (s : Sec (SheafOfModules.unit (holomorphicStructureSheaf E M)) V) :
    BaseMap.sec (Trace.incl (X := TopCat.of M) (f ⁻¹' {b}))
      (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap V
      (ρ (holomorphicStructureSheaf E M) e
        (pull (holomorphicFunctionsMap hf).ringMap U r) • s) = 0 := by
  apply Subtype.ext
  funext x
  change r ⟨f x.val.val, e x.property⟩ * (show HolomorphicFunction E V from s) ⟨x.val.val, x.property⟩ = 0
  have hx : f x.val.val = b := x.val.property
  have he : (⟨f x.val.val, e x.property⟩ : U) = ⟨b, hb⟩ := Subtype.ext hx
  rw [he, hr, zero_mul]

end ComplexGeometry
