/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/LocalSymbol/Principal.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Classical

/-!
# The principal symbol of a classical symbol on an open set

For an open set `U ⊆ ℝⁿ` of positions, the principal symbol of a classical symbol `a` of order `m`
on `U` (`TauCeti.LocalClassicalSymbol`) is its leading homogeneous term `a_m`, a homogeneous symbol
of degree `m` on `U`. This file proves that it fits into the exact sequence

`0 → S^{m-1}_cl(U) → S^m_cl(U) → H^m(U) → 0`

of complex vector spaces, as on `ℝⁿ` (`TauCeti.ClassicalSymbol.principalEquiv`), and that every
map in it commutes with restriction to smaller open sets, with the cut-off extension to `ℝⁿ` and
with the restriction of classical symbols on `ℝⁿ`. In a chart of a manifold this is the local
form of the principal symbol sequence of classical pseudodifferential operators; its compatibility
with restrictions is what lets the chartwise quotients be compared on overlaps.

* `TauCeti.LocalClassicalSymbol.principal`: the principal symbol, with
  `TauCeti.LocalClassicalSymbol.exists_sub_cutoffSymbol_principal`: the full symbol and its cut-off
  principal symbol differ by a symbol of order `m - 1` on `U`.
* `TauCeti.LocalClassicalSymbol.ofHomogeneous`: the classical symbol `χ(ξ) a(x, ξ)` of a single
  homogeneous term, whose principal symbol is `a`
  (`TauCeti.LocalClassicalSymbol.principal_surjective`).
* `TauCeti.LocalClassicalSymbol.inclusion`: a classical symbol of order `m - k`, `k ∈ ℕ`, is
  classical of order `m`, with `k` leading terms equal to zero.
* `TauCeti.LocalClassicalSymbol.tail`: the remainder `a - χ(ξ) a_m` after the principal term, a
  classical symbol of order `m - 1`.
* `TauCeti.LocalClassicalSymbol.principal_eq_zero_iff_exists_inclusion` and
  `TauCeti.LocalClassicalSymbol.ker_principalLinearMap`: the principal symbol vanishes exactly on
  the classical symbols of order `m - 1`; `TauCeti.LocalClassicalSymbol.principal_eq_zero_iff`:
  equivalently, exactly when the full symbol is a symbol of order `m - 1` on `U`.
* `TauCeti.LocalClassicalSymbol.principalEquiv`: the principal symbol identifies the quotient by
  the classical symbols of order `m - 1` with the homogeneous symbols of degree `m` on `U`.
* `TauCeti.LocalClassicalSymbol.principal_restrict`,
  `TauCeti.LocalClassicalSymbol.principal_extend` and
  `TauCeti.ClassicalSymbol.principal_restrict`, with the corresponding statements for
  `inclusion` and `ofHomogeneous`: the compatibility with restriction and cut-off extension.

## References

* R. Melrose, *Pseudodifferential operators on Euclidean space*, MIT 18.199 (2008), Chapter 2,
  §2.9, Lemma 2.5.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.5.
-/

public section

noncomputable section

open scoped ContDiff
open Set Filter

namespace TauCeti

variable {n : ℕ}

namespace LocalClassicalSymbol

variable {U U' : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-! ### The principal symbol -/

section Principal

variable (a b : LocalClassicalSymbol U V W m)

/-- The principal symbol of a classical symbol of order `m` on `U`: its leading homogeneous term
`a_m`, of degree `m`. -/
def principal : LocalHomogeneousSymbol U V W m :=
  (a.term 0).castDegree (by simp)

theorem principal_def : a.principal = (a.term 0).castDegree (by simp) :=
  (rfl)

@[simp]
theorem coefficient_principal : a.principal.coefficient = (a.term 0).coefficient :=
  LocalHomogeneousSymbol.coefficient_castDegree _ _

end Principal

/-! ### Single homogeneous terms -/

section OfHomogeneous

variable (χ : FrequencyCutoff (CoordinateSpace n)) (a : LocalHomogeneousSymbol U V W m)

end OfHomogeneous

/-! ### Inclusion of orders -/

section Inclusion

variable {m' : ℝ}

variable (k : ℕ) (hk : m' = m - k) (b : LocalClassicalSymbol U V W m')

end Inclusion

/-! ### Removing the leading term -/

section Tail

variable (χ : FrequencyCutoff (CoordinateSpace n)) (a : LocalClassicalSymbol U V W m)

end Tail

/-! ### The principal symbol sequence

The principal symbol fits into the exact sequence `0 → S^{m-1}_cl(U) → S^m_cl(U) → H^m(U) → 0`:
it is surjective onto the homogeneous symbols of degree `m` on `U`, and its kernel is the image of
the classical symbols of order `m - 1` on `U`. -/

section PrincipalSequence

end PrincipalSequence

/-! ### Restriction and cut-off extension -/

section Restrict

variable {U'' : TopologicalSpace.Opens (CoordinateSpace n)} {m' : ℝ}

end Restrict

section Extend

variable {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) {m' : ℝ}

/-- The principal symbol commutes with the cut-off extension to `ℝⁿ`. -/
@[simp]
theorem principal_extend (a : LocalClassicalSymbol U V W m) :
    (extend ψ hψ hψU a).principal = LocalHomogeneousSymbol.extend ψ hψ hψU a.principal :=
  HomogeneousSymbol.ext (funext fun p => by simp)

end Extend

end LocalClassicalSymbol

namespace ClassicalSymbol

variable {U : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m m' : ℝ}

/-- The principal symbol of the restriction of a classical symbol on `ℝⁿ` to an open set is the
restriction of its principal symbol. -/
@[simp]
theorem principal_restrict (a : ClassicalSymbol n V W m) :
    (restrict U a).principal = HomogeneousSymbol.restrict U a.principal := by
  rw [LocalClassicalSymbol.principal_def, term_restrict, principal_def,
    HomogeneousSymbol.restrict_castDegree]

end ClassicalSymbol

end TauCeti
