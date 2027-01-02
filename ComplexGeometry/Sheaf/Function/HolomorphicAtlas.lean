module

public import ComplexGeometry.Sheaf.Function.HolomorphicFunctions
public import ComplexGeometry.AnalyticSet.Basic
public import Oka.AnalyticAtlas
public import Oka.SteinIdeal
import ComplexGeometry.Manifold.Chart.CoordinateSections

/-!
# The analytic atlas and the structure morphism of a complex manifold

The local embedding is obtained from a manifold chart by a continuous
complex linear change of coordinates. Both pullback and local
representation use the original sections on the underlying manifold.
-/

@[expose] public noncomputable section

open Function Set Filter CategoryTheory TopologicalSpace IsManifold Oka
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M N : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {f : M → N}

theorem isAnalyticSubset_iff_stein {S : Set M} :
    IsAnalyticSubset E S ↔ Stein.AnalyticSubset (holomorphicFunctions E M) S := Iff.rfl

def holomorphicFunctionsMap (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) :
    Grauert.Map (holomorphicFunctions E M) (holomorphicFunctions F N)
      (TopCat.ofHom ⟨f,hf.continuous⟩) where
  ringMap := holomorphicStructureMap hf
  ev _ _ := rfl

variable (E M) [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem holomorphicFunctions_localEmbeddings :
    Grauert.LocalEmbeddings (holomorphicFunctions E M) := by
  let d := Module.finrank ℂ E
  let l : E ≃L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  intro p
  let U := chartOpen E p
  let u : U → Fin d → ℂ := fun x ↦ l (chartAt E p x.val)
  have he : Topology.IsOpenEmbedding u :=
    l.toHomeomorph.isOpenEmbedding.comp (chartAt E p).isOpenEmbedding_restrict
  refine ⟨U,mem_chart_source E p,d,u,he.isEmbedding,?_,?_,?_⟩
  · intro x
    refine ⟨0,fun _ _ ↦ 0,fun _ ↦ analyticAt_const,?_⟩
    filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ _ ↦ rfl,fun _ ↦ hz⟩
  · intro V g hg
    have hv : Stein.Open.up U V ≤ chartOpen E p := Stein.Open.up_le U
    obtain ⟨s,hs⟩ := exists_section_of_analytic_on_chart l hv g (by
      rintro _ ⟨x,hx,rfl⟩
      exact hg x hx)
    exact ⟨s,fun x ↦ hs ⟨x.val.val,⟨x.val,x.2,rfl⟩⟩⟩
  · intro x V hx s
    have hv : Stein.Open.up U V ≤ chartOpen E p := Stein.Open.up_le U
    obtain ⟨g,hg,heq⟩ := exists_analytic_on_chart_of_section l hv s ⟨x.val,⟨x,hx,rfl⟩⟩
    exact ⟨g,hg,Eventually.of_forall fun y hy ↦ heq ⟨y.val,⟨y,hy,rfl⟩⟩⟩

theorem holomorphicFunctions_atlas : Grauert.Atlas (holomorphicFunctions E M) := by
  let := ChartedSpace.locallyCompactSpace E M
  exact (holomorphicFunctions_localEmbeddings E M).atlas

end ComplexGeometry
