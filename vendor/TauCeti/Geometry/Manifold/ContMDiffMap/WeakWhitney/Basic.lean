/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiffMap/WeakWhitney/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Maps.Basic

/-!
# The weak Whitney topology in one global chart

For maps between normed spaces, the weak Whitney `C^n` topology is the initial topology for all
iterated derivatives of order at most `n`, each regarded as a continuous map with the compact-open
topology. Thus a family converges precisely when every derivative converges uniformly on compact
sets (in the compact-open sense).

This is the global-chart building block for the weak Whitney topology on smooth maps between
manifolds. On a manifold, the same construction is applied to coordinate representatives on
compact subsets of chart domains. In particular, for `n = ∞` it supplies the chart-level
topology used to topologize diffeomorphism groups.

We also characterize continuity of arbitrary families by their compact-open derivative maps.
When `E` is locally compact, this is equivalent to joint continuity of every spatial derivative;
no differentiability in the parameter is required for this characterization.

## Main definitions

* `ContMDiffMap.iteratedFDerivContinuousMap`: the `m`th derivative of a bundled `C^n` map,
  bundled as a continuous map.
* `ContMDiffMap.weakWhitneyJet`: the family of all compact-open-valued derivatives through
  order `n`.
* `ContMDiffMap.weakWhitneyTopology`: the initial topology induced by the compact-open topologies
  of all derivatives through order `n`.

## Main results

* `ContMDiffMap.continuous_iteratedFDerivContinuousMap`: every derivative projection is
  continuous for the weak Whitney topology.
* `ContMDiffMap.continuous_toContinuousMap`: forgetting differentiability continuously maps the
  weak Whitney topology to the compact-open topology.
* `ContMDiffMap.isInducing_weakWhitneyJet`: the weak Whitney topology is exactly the topology
  induced by the full jet.
* `ContMDiffMap.isEmbedding_weakWhitneyJet`: the full jet realizes the weak Whitney map space as
  a subspace of the product of compact-open map spaces.
* `ContMDiffMap.tendsto_weakWhitney_iff`: convergence is equivalent to compact-open convergence
  of every derivative through order `n`.
* `ContMDiffMap.tendsto_weakWhitney_iff_eventually_mapsTo`: the same criterion in terms of the
  compact-open subbasic sets.
* `ContMDiffMap.continuous_weakWhitney_iff`: a family is continuous exactly when every derivative
  through order `n` is continuous as a compact-open-valued map.
* `ContMDiffMap.continuous_weakWhitney_iff_continuous_iteratedFDeriv`: for locally compact `E`,
  a family is continuous exactly when every derivative through order `n` is jointly continuous
  in the parameter and the point.

The construction follows M. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33,
Chapter 2, §1, specialized to maps whose source and target each have one global chart.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞}

/-- The `m`th derivative of a bundled `C^n` map between normed spaces, bundled as a continuous
map. The bound `m ≤ n` guarantees that this derivative is continuous. -/
noncomputable def iteratedFDerivContinuousMap
    (f : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯)
    (m : ℕ) (hm : m ≤ n) :
    C(E, E [×m]→L[𝕜] F) :=
  ⟨fun x ↦ iteratedFDeriv 𝕜 m f x,
    f.contMDiff.contDiff.continuous_iteratedFDeriv hm⟩

@[simp]
theorem iteratedFDerivContinuousMap_apply
    (f : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯)
    (m : ℕ) (hm : m ≤ n) (x : E) :
    iteratedFDerivContinuousMap f m hm x = iteratedFDeriv 𝕜 m f x :=
  (rfl)

/-- The weak Whitney `C^n` jet of a bundled map is the family of its derivatives of every order
at most `n`, each bundled as a continuous map with the compact-open topology. -/
noncomputable def weakWhitneyJet
    (f : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯) :
    (m : {m : ℕ // m ≤ n}) → C(E, E [×(m : ℕ)]→L[𝕜] F) :=
  fun m ↦ iteratedFDerivContinuousMap f m m.property

@[simp]
theorem weakWhitneyJet_apply
    (f : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯)
    (m : {m : ℕ // m ≤ n}) :
    weakWhitneyJet f m = iteratedFDerivContinuousMap f m m.property :=
  (rfl)

/-- The weak Whitney `C^n` topology on bundled `C^n` maps between normed spaces. It is the
coarsest topology making the compact-open-valued derivative maps of every order `m ≤ n`
continuous. -/
@[instance_reducible]
noncomputable def weakWhitneyTopology :
    TopologicalSpace C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯ :=
  TopologicalSpace.induced weakWhitneyJet inferInstance

/-- Bundled `C^n` maps between normed spaces carry the weak Whitney topology. -/
noncomputable instance instTopologicalSpaceWeakWhitney :
    TopologicalSpace C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯ :=
  weakWhitneyTopology

/-- The full weak Whitney jet is continuous. -/
theorem continuous_weakWhitneyJet :
    Continuous (weakWhitneyJet :
      C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯ →
        (m : {m : ℕ // m ≤ n}) → C(E, E [×(m : ℕ)]→L[𝕜] F)) :=
  continuous_induced_dom

/-- The `m`th derivative map from the weak Whitney `C^n` topology to the compact-open topology is
continuous. -/
theorem continuous_iteratedFDerivContinuousMap (m : ℕ) (hm : m ≤ n) :
    Continuous (fun f : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯ ↦
      iteratedFDerivContinuousMap f m hm) := by
  simpa [Function.comp_def] using (continuous_apply ⟨m, hm⟩).comp continuous_weakWhitneyJet

/-- The weak Whitney topology is exactly the topology induced by the full jet. -/
theorem isInducing_weakWhitneyJet :
    IsInducing (weakWhitneyJet :
      C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯ →
        (m : {m : ℕ // m ≤ n}) → C(E, E [×(m : ℕ)]→L[𝕜] F)) :=
  ⟨rfl⟩

/-- Continuity into the weak Whitney topology is equivalent to continuity of each derivative
as a map into its compact-open function space. -/
theorem continuous_weakWhitney_iff {X : Type*} [TopologicalSpace X]
    {f : X → C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯} :
    Continuous f ↔ ∀ (m : ℕ) (hm : m ≤ n),
      Continuous (fun p ↦ iteratedFDerivContinuousMap (f p) m hm) := by
  rw [isInducing_weakWhitneyJet.continuous_iff]
  simp only [continuous_pi_iff, Function.comp_apply, weakWhitneyJet_apply,
    Subtype.forall]

/-- A family is continuous in the weak Whitney topology if every spatial derivative through
order `n` varies jointly continuously in the parameter and evaluation point. -/
theorem continuous_weakWhitney_of_continuous_iteratedFDeriv {X : Type*} [TopologicalSpace X]
    {f : X → C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯}
    (hf : ∀ (m : ℕ), m ≤ n →
      Continuous (fun z : X × E ↦ iteratedFDeriv 𝕜 m (f z.1) z.2)) :
    Continuous f :=
  continuous_weakWhitney_iff.mpr fun m hm ↦
    ContinuousMap.continuous_of_continuous_uncurry _ <| by
      simpa [Function.uncurry_def] using hf m hm

end ContMDiffMap
