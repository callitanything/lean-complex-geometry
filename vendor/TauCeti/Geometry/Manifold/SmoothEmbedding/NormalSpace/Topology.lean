/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/SmoothEmbedding/NormalSpace/Topology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The topology of the intrinsic normal bundle

Give the total space of intrinsic normal classes the quotient topology from the ambient
tangent bundle pulled back along the embedding. This construction uses no metric or
complement, and applies to embeddings in arbitrary ambient manifolds. Its projection and
zero section are continuous.

A commuting square with C¹ ambient map induces a continuous map of these total spaces: the
ambient tangent map descends through the quotient. This is
the topological compatibility needed to express normal-bundle coordinates in different
ambient manifold charts.

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition, the normal-bundle
construction preceding Theorem 6.24. The fibre maps are the existing `SmoothEmbedding.normalMap`.
-/

public section

noncomputable section

open Bundle Function Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H G M N K : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] {n : ℕ∞ω}

/-- Take normal classes in the pulled-back ambient tangent bundle. The model parameter
`K` of the target total space does not affect the quotient construction. -/
def normalQuotientMap (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (p : TotalSpace F ((f : M → N) *ᵖ (TangentSpace J))) :
    TotalSpace K (fun x => f.isImmersion.NormalSpace x hn) :=
  ⟨p.proj, f.isImmersion.normalClass p.proj hn p.snd⟩

omit [IsManifold J 1 N] in
/-- The quotient map preserves the base and takes the fibrewise normal class. -/
@[simp] theorem normalQuotientMap_apply (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (p : TotalSpace F ((f : M → N) *ᵖ (TangentSpace J))) :
    f.normalQuotientMap (K := K) hn p = ⟨p.proj, f.isImmersion.normalClass p.proj hn p.snd⟩ := (rfl)

omit [IsManifold J 1 N] in
/-- Every point of the intrinsic normal total space has an ambient tangent representative. -/
theorem normalQuotientMap_surjective (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) :
    Surjective (f.normalQuotientMap (K := K) hn) := by
  rintro ⟨x, w⟩
  obtain ⟨v, rfl⟩ := f.isImmersion.normalClass_surjective x hn w
  exact ⟨⟨x, v⟩, rfl⟩

/-- The intrinsic normal total space has the quotient topology from the pulled-back
ambient tangent bundle. -/
instance instTopologicalSpaceNormalBundle (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) :
    TopologicalSpace (TotalSpace K (fun x => f.isImmersion.NormalSpace x hn)) :=
  TopologicalSpace.coinduced (f.normalQuotientMap hn) inferInstance

/-- Ambient tangent representatives give a quotient map onto the intrinsic normal bundle. -/
theorem isQuotientMap_normalQuotientMap (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) :
    IsQuotientMap (f.normalQuotientMap (K := K) hn) where
  eq_coinduced := rfl
  surjective := f.normalQuotientMap_surjective hn

/-- A map out of the normal bundle is continuous exactly when its expression on ambient
tangent representatives is continuous. -/
theorem continuous_normalBundle_iff (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    {X : Type*} [TopologicalSpace X]
        {q : TotalSpace K (fun x => f.isImmersion.NormalSpace x hn) → X} :
    Continuous q ↔ Continuous (q ∘ f.normalQuotientMap hn) :=
  (f.isQuotientMap_normalQuotientMap hn).continuous_iff

/-- The intrinsic normal-bundle projection is continuous. -/
theorem continuous_normalBundle_proj (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) :
    Continuous (π K (fun x => f.isImmersion.NormalSpace x hn)) := by
  rw [f.continuous_normalBundle_iff hn]
  exact Pullback.continuous_proj F (TangentSpace J) (f : M → N)

section Map

variable {E' F' H' G' M' N' K' : Type*}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [TopologicalSpace H'] [TopologicalSpace G']
  {I' : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 F' G'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace N'] [ChartedSpace G' N'] {m : ℕ∞ω}

end Map

end TauCeti.SmoothEmbedding
