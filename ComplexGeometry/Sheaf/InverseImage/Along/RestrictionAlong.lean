module

public import ComplexGeometry.Sheaf.Function.HypersurfaceValues
public import ComplexGeometry.Sheaf.Function.HolomorphicValues
public import ComplexGeometry.Manifold.Open.LocalOpenTarget
public import ANNS.ChapterII.CechBaseSingular

/-!
# Restriction of functions and cohomology to a subset
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E F : Type*} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F N]
  {Z : Set M} {G : Type} [AddCommGroup G]

variable (E F) in
/-- Local extension at a point is enough to pull back holomorphic functions
from the target to the sheaf of restrictions on the source subset. -/
def LocallyExtendsToManifold (g : C(↥Z, N)) : Prop :=
  ∀ z : Z, ∃ f : M → N, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f z.val ∧
    ∀ᶠ x in 𝓝 z, f x.val = g x

namespace LocallyExtendsToManifold

variable {g : C(↥Z, N)} (hg : LocallyExtendsToManifold E F g)

include hg in
theorem comp (U : Opens N) (s : HolomorphicFunction F U) :
    IsHolomorphicRestriction E (Z := Z) (U := Opens.comap g U)
      (fun x ↦ s ⟨g x.val, x.property⟩) := by
  intro x
  obtain ⟨f, hf, he⟩ := hg x.val
  have hx : f x.val.val ∈ U := by rw [he.self_of_nhds]; exact x.property
  obtain ⟨ψ, hψ, hψf⟩ := exists_contMDiffAt_to_open hf hx
  refine ⟨fun y ↦ s (ψ y), s.property.contMDiffAt.comp _ hψ, ?_⟩
  have ht : Tendsto (fun y : Opens.comap g U ↦ y.val) (𝓝 x) (𝓝 x.val) :=
    continuous_subtypeVal.continuousAt.tendsto
  filter_upwards [ht.eventually he, (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt.tendsto.eventually hψf] with y hy hψy
  apply congrArg s
  apply Subtype.ext
  exact (hψy.trans hy).symm

def restrictionMap :
    holomorphicAdditiveSheaf F N ⟶
      (BaseMap.push (TopCat.ofHom g)).obj (holomorphicRestrictions E Z).sheaf where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom {
      toFun := fun s ↦ ⟨_, hg.comp U.unop s⟩
      map_zero' := by
        rfl
      map_add' := by
        intro s t
        rfl
    }
    naturality := by
      intro U V i
      rfl
  }

def pullback (q : ℕ) :
    holomorphicCohomology F N q →+ Hs (holomorphicRestrictions E Z).sheaf q :=
  BaseMap.pullSheaf (TopCat.ofHom g) hg.restrictionMap q

theorem pullback_constant (k : G →+ ℂ) (q : ℕ) (x : Hs (GX (TopCat.of N) G) q) :
    hg.pullback q (Sheaf.H.map (constantToHolomorphic F N k) q x) =
      Sheaf.H.map (constantToRestrictions E Z k) q
        (BaseMap.pullConstant (TopCat.ofHom g) G q x) := by
  have hsquare : constantToHolomorphic F N k ≫ hg.restrictionMap =
      BaseMap.constant (TopCat.ofHom g) G ≫
        (BaseMap.push (TopCat.ofHom g)).map (constantToRestrictions E Z k) := by
    ext U s
    rfl
  exact (BaseMap.pullSheaf_square (TopCat.ofHom g) (BaseMap.constant (TopCat.ofHom g) G)
    hg.restrictionMap (constantToHolomorphic F N k) (constantToRestrictions E Z k)
    hsquare x)

end LocallyExtendsToManifold

end ComplexGeometry
