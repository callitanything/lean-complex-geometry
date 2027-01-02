module

import ComplexGeometry.Manifold.Meromorphic.FractionIdentity
public import ComplexGeometry.Manifold.Meromorphic.Basic
import ComplexGeometry.Manifold.Germ.AnalyticChart
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# Gluing meromorphic functions from compatible local fractions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open holomorphicGerms MeromorphicFunction

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]

/-- For each center, check the cross product with the chosen fraction at each
nearby point as an equality of germs at the latter point. -/
theorem exists_of_local_cross {a b : Y → Y → ℂ}
    (ha : ∀ y, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (a y) y)
    (hb : ∀ y, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (b y) y)
    (hn : ∀ y, ofFun (hb y) ≠ 0)
    (he : ∀ y, ∀ᶠ z in 𝓝 y, a z * b y =ᶠ[𝓝 z] a y * b z) :
    ∃ F : meromorphicFunctions E Y, ∀ y, RepresentsAt E F.val (a y) (b y) y := by
  let f (y : Y) := toFraction E y (ofFun (ha y)) / toFraction E y (ofFun (hb y))
  have h (y : Y) : RepresentsAt E f (a y) (b y) y := ⟨ha y,hb y,hn y,rfl⟩
  refine ⟨⟨f,?_⟩,h⟩
  intro y
  refine ⟨a y,b y,?_⟩
  filter_upwards [eventually_contMDiffAt_scalar (ha y),eventually_ne_zero_ofFun (hb y) (hn y),
    he y] with z hz hz' haz
  obtain ⟨hbz,hnz⟩ := hz'
  exact ((h z).iff_cross hz hbz hnz).mpr haz

end ComplexGeometry.meromorphicFunctions
