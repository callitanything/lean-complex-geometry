/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/HomogeneousSymbol/IteratedFDeriv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Deriv
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous

/-!
# Fréchet and mixed derivatives of homogeneous symbols

At a nonzero frequency a homogeneous symbol is smooth, so its Fréchet derivatives in the position
and the frequency behave like those of a smooth function there, and inherit the homogeneity of the
symbol. This file develops smooth local representatives, higher Fréchet derivative homogeneity and
bounds, mixed coordinate derivatives on `ℝⁿ × ℝⁿ`, and the pointwise jet comparison bounds.

## Main results

* `TauCeti.HomogeneousSymbol.exists_contDiff_eventuallyEq_coefficient`: near every nonzero
  frequency, a homogeneous symbol agrees with a smooth function on the whole space.
* `TauCeti.HomogeneousSymbol.iteratedFDeriv_coefficient_smul_frequency` and
  `TauCeti.HomogeneousSymbol.iteratedFDeriv_coefficient_smul_frequency_append`: the derivative of
  `a` in `j` position directions and `l` frequency directions is homogeneous of degree `m - l`.
* `TauCeti.HomogeneousSymbol.exists_norm_iteratedFDeriv_le`: on a proper frequency space, the
  derivative in `j` position directions and `l` frequency directions is bounded by
  `C ‖ξ‖ ^ (m - l)` for positions in a compact set and nonzero frequencies.
* `TauCeti.HomogeneousSymbol.iteratedFDeriv_coefficient_sub`: at a nonzero frequency, the higher
  derivatives of `a - b` are the differences of those of `a` and `b`.
* `TauCeti.HomogeneousSymbol.exists_norm_mixedDeriv_le`,
  `TauCeti.HomogeneousSymbol.mixedDeriv_coefficient_smul_frequency`,
  `TauCeti.HomogeneousSymbol.mixedDeriv_coefficient_add`, and
  `TauCeti.HomogeneousSymbol.mixedDeriv_spatialDeriv_frequencyDeriv`: growth, homogeneity,
  additivity, and iteration of the mixed partial derivatives `∂_x^α ∂_ξ^β a` on `ℝⁿ × ℝⁿ`.
* `TauCeti.HomogeneousSymbol.norm_mixedDeriv_coefficient_le`: at a nonzero frequency, the mixed
  derivative `∂_x^α ∂_ξ^β a` is bounded by the Fréchet derivative of order `|α| + |β|`.
* `TauCeti.HomogeneousSymbol.norm_iteratedFDeriv_coefficient_le_sum`: conversely, the Fréchet
  derivative of order `k` is bounded by the sum of the mixed derivatives along the words of length
  `k` in position and frequency letters.

Higher derivatives are full Fréchet derivatives on `X × E`; a derivative in `j` position
directions `u` and `l` frequency directions `w` is the iterated derivative evaluated on
`Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i))`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2.
-/

public section

open Filter
open scoped ContDiff Topology

namespace TauCeti

namespace HomogeneousSymbol

variable {X E V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-! ### Smooth local representatives and higher Fréchet derivatives -/

section IteratedDeriv

variable (a : HomogeneousSymbol X E V W m)

/-- On a proper frequency space, the derivatives of a homogeneous symbol of degree `m` in `j`
position directions and `l` frequency directions are bounded by `C ‖ξ‖ ^ (m - l)` for positions
in a compact set and nonzero frequencies `ξ`. -/
theorem exists_norm_iteratedFDeriv_le [ProperSpace E] {K : Set X} (hK : IsCompact K)
    (j l : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → ∀ (u : Fin j → X) (w : Fin l → E),
      ‖iteratedFDeriv ℝ (j + l) a.coefficient (x, ξ)
          (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i)))‖ ≤
        C * ‖ξ‖ ^ (m - l) * (∏ i, ‖u i‖) * ∏ i, ‖w i‖ :=
  exists_norm_iteratedFDeriv_append_le_of_smul_snd_eq hK a.contDiffOn_coefficient
    (fun x ξ _ t ht ↦ a.homogeneous x ξ t ht) (mod_cast le_top)

end IteratedDeriv

/-! ### Mixed coordinate derivatives -/

section MixedDeriv

variable {n : ℕ}

end MixedDeriv

end HomogeneousSymbol

end TauCeti
