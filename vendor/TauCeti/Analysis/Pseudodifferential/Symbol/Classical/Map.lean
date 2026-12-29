/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Symbol/Classical/Map.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map

/-!
# Coefficient maps of classical symbols

A continuous real-linear map on coefficient spaces acts term by term on a classical symbol and
commutes with spatial and frequency differentiation. Applications include scalar symbols acting
by the identity and pointwise adjoints of symbols between complex Hilbert spaces.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.5
  and Proposition 18.1.3.
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.17) and (4.1)–(4.6).
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2, §2.9, Lemma 2.5.
-/

public section

noncomputable section

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

open HomogeneousSymbol

namespace ClassicalSymbol

section Map

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W'))

/-- The image `(x, ξ) ↦ Φ (a(x, ξ))` of a classical symbol under a continuous real-linear map `Φ`
of the coefficient spaces is classical of the same order, with the images `Φ ∘ a_{m-j}` of the
homogeneous terms of `a`. -/
def map (a : ClassicalSymbol n V W m) : ClassicalSymbol n V' W' m where
  toSymbol := a.toSymbol.map Φ
  term j := (a.term j).map Φ
  exists_remainder' := ⟨default, fun N => ⟨(a.remainder default N).map Φ, fun p => by
    simp [map_sum, map_smul]⟩⟩

variable (a : ClassicalSymbol n V W m)

@[simp]
theorem toSymbol_map : (a.map Φ).toSymbol = a.toSymbol.map Φ :=
  (rfl)

end Map

/-! ### Scalar symbols times the identity -/

section Scalar

variable (p : ClassicalSymbol n ℂ ℂ m)

end Scalar

/-! ### The pointwise adjoint -/

section PointwiseAdjoint

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable (a b : ClassicalSymbol n V W m)

end PointwiseAdjoint

end ClassicalSymbol

end TauCeti
