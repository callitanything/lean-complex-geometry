/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/LocalHomology/ProperExtension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Homotopy.Affine
import TauCeti.Analysis.Normed.Module.Ball.Radial.ProperExtension
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Topology.Maps.Proper.Metric

/-!
# Proper radial extensions preserving local index and local surjectivity

Let `E` and `F` be finite-dimensional real normed spaces of the same dimension `n`, oriented by
homological orientations `o` and `o'` (`TauCeti.HomologicalOrientation`). If `f : E → F` is a
continuous map for which `x` is the only solution of `f z = f x` in the ball of radius `r` about
`x`, and `f` stays at distance at least `δ > 0` from `f x` on the sphere of radius `r`, then the
proper radial extension (`ContinuousOn.exists_isProperMap_eqOn_closedBall_and_le_norm_sub`) yields
a proper map `g : E → F` agreeing with `f` on the closed ball whose global degree equals the local
index of `f` at `x`
(`TauCeti.HomologicalOrientation.exists_isProperMap_eqOn_localIndex_eq_degree`).

Two consequences follow:

* **Local surjectivity at a point of nonzero local index.** If `o.localIndex o' f x ≠ 0`, then `f`
  carries every neighbourhood of `x` to a neighbourhood of `f x`
  (`TauCeti.HomologicalOrientation.image_mem_nhds_of_localIndex_ne_zero`).
* **Perturbation by a small linear term.** For a self-map `f : E → E` and a small real scalar `ε`
  with `|ε| * r < δ`, the straight-line homotopy between the proper extension `g` and its radial
  perturbation `g + ε • ρ(· - x)` keeps the fibre over `f x` inside `I × closedBall x r`, so the
  perturbed map is proper, agrees with `f + ε • (· - x)` on the closed ball, and still has degree
  equal to the local index of `f` at `x`
  (`TauCeti.HomologicalOrientation.exists_isProperMap_localIndex_eq_degree`).

## Main results

* `TauCeti.HomologicalOrientation.exists_isProperMap_eqOn_localIndex_eq_degree`: proper radial
  extension from an isolating closed ball whose degree equals the local index.
* `TauCeti.HomologicalOrientation.image_mem_nhds_of_localIndex_ne_zero`: a map with nonzero local
  index at `x` maps every neighbourhood of `x` to a neighbourhood of `f x`.
* `TauCeti.HomologicalOrientation.exists_isProperMap_localIndex_eq_degree`: proper radial
  extension of `f + ε • (· - x)` preserving the local index as global degree.
-/

public section

noncomputable section

open Filter Metric Module Set Topology

namespace TauCeti

namespace HomologicalOrientation

section DifferentSpaces

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  (o : HomologicalOrientation E E n) (o' : HomologicalOrientation F F n)

/-- If `x` is the only solution of `f z = f x` in the ball of radius `r` about `x`, and `f` stays
at distance at least `δ > 0` from `f x` on the sphere of radius `r`, then `f` agrees on the closed
ball with a proper map `g` which stays at distance at least `δ` from `f x` outside the open ball,
whose fibre over each value `y` within `δ` of `f x` is the set of solutions of `f z = y` in the
open ball, and the local index of `f` at `x` is the degree of `g`. -/
theorem exists_isProperMap_eqOn_localIndex_eq_degree (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    {f : C(E, F)} {x : E} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hfδ : ∀ z ∈ sphere x r, δ ≤ ‖f z - f x‖) (hiso : ∀ z ∈ ball x r, f z = f x → z = x) :
    ∃ g : C(E, F), IsProperMap g ∧ EqOn g f (closedBall x r) ∧
      (∀ z, r ≤ dist z x → δ ≤ ‖g z - f x‖) ∧
      (∀ y, ‖y - f x‖ < δ → g ⁻¹' {y} = {z ∈ ball x r | f z = y}) ∧
      o.localIndex o' f x = o.degree o' hE g := by
  have hrpos : 0 < r := hr.lt_of_ne' fun h ↦ (hfδ x (by simp [h])).not_gt (by simpa using hδ)
  obtain ⟨g, hgp, hgf, hgout⟩ :=
    f.continuous.continuousOn.exists_isProperMap_eqOn_closedBall_and_le_norm_sub hr hδ hfδ
  -- Outside the open ball `g` stays at distance at least `δ` from `f x`, so its fibre over a value
  -- `y` within `δ` of `f x` is the set of solutions in the open ball.
  have hgfib (y : F) (hy : ‖y - f x‖ < δ) : g ⁻¹' {y} = {z ∈ ball x r | f z = y} :=
    hgf.preimage_singleton_eq_of_le_norm_sub hgout hy
  refine ⟨g, hgp, hgf, hgout, hgfib, ?_⟩
  -- `x` is the only preimage of `f x` under `g`, so the local index is the degree.
  have hfib₀ : g ⁻¹' {f x} = {x} := by
    rw [hgfib (f x) (by rwa [sub_self, norm_zero])]
    ext z
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hz ↦ hiso z hz.1 hz.2, by rintro rfl; exact ⟨mem_ball_self hrpos, rfl⟩⟩
  have hgf_nhds : g =ᶠ[𝓝 x] f :=
    eventually_of_mem (ball_mem_nhds x hrpos) fun _ hw ↦ hgf (ball_subset_closedBall hw)
  rw [o.localIndex_congr o' hF hgf_nhds.symm, ← o.localDegree_eq_localIndex o' hE hF g hfib₀,
    o.localDegree_eq_degree o' hE hF hgp]

end DifferentSpaces

section SelfMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  (o o' : HomologicalOrientation E E n)

end SelfMap

end HomologicalOrientation

end TauCeti
