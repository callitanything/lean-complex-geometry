/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/RiemannSurface/Differential/FiniteDimensional.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Sheaf
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Twist
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.FiniteDimensional

/-!
# Finite-dimensionality of holomorphic differentials

The holomorphic differentials on a compact connected Riemann surface form a finite-dimensional
complex vector space. This is the space of global sections of the holomorphic cotangent sheaf,
whose dimension is compared with the genus by Serre duality.

If there is a nonzero holomorphic differential `ω`, division by `ω` embeds this space into
meromorphic functions with poles bounded by `div ω`. These are precisely the image of the
finite-dimensional divisor-section space `𝒪_(div ω)(X)`. Unique continuation ensures that
`ω` has finite order everywhere. If there is no nonzero differential, the conclusion is
immediate. No existence of a nonzero differential or meromorphic map is assumed.

More generally, the global sections of the sheaf `Ω_D` of meromorphic differentials with divisor
at least `-D` form a finite-dimensional space for every divisor `D`
(`TauCeti.RiemannSurface.finiteDimensional_differentialSheaf_globalSections`). A nonzero global
section `θ` has finite order everywhere by unique continuation, and `Ω_D ≅ 𝒪_(D + div θ)`
(`TauCeti.RiemannSurface.differentialSheafIsoDivisorSheafAdd`) reduces to divisor sections.

## References

* O. Forster, *Lectures on Riemann Surfaces*, §§16–17, for divisor section spaces and
  holomorphic differentials.
-/

public noncomputable section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]

namespace OneForm

end OneForm

/-- **Finite-dimensionality of `H⁰(X, Ω_D)`.** On a compact connected Riemann surface the global
sections of `Ω_D` form a finite-dimensional complex vector space, for every divisor `D`. No
nonzero meromorphic `1`-form is assumed to exist: if there is a nonzero section `θ`, it serves as
the `1`-form in `Ω_D ≅ 𝒪_(D + div θ)`. -/
instance finiteDimensional_differentialSheaf_globalSections [CompactSpace X]
    (D : AlgebraicGeometry.WeilDivisor X) :
    FiniteDimensional ℂ ((differentialSheaf D).obj.obj (Opposite.op ⊤)) := by
  rcases subsingleton_or_nontrivial (differentialSections D ⊤) with h | h
  · exact Module.Finite.equiv (differentialSheafSectionsEquiv D ⊤).symm
  obtain ⟨s, hs⟩ := exists_ne (0 : differentialSections D ⊤)
  let θ := differentialSections.toOneForm D s
  let e : (differentialSheaf D).obj.obj (Opposite.op ⊤) ≅
      (divisorSheaf (D + θ.divisor)).obj.obj (Opposite.op ⊤) :=
    ((CategoryTheory.sheafToPresheaf _ _).mapIso
      (differentialSheafIsoDivisorSheafAdd θ
        (fun x ↦ (differentialSections.isDifferentialSectionAt_toOneForm s x).meromorphicAt)
        (differentialSections.order_toOneForm_ne_top hs) D)).app (Opposite.op ⊤)
  exact Module.Finite.equiv e.toLinearEquiv.symm

end TauCeti.RiemannSurface
