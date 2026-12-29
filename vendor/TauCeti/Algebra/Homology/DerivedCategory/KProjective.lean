/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/DerivedCategory/KProjective.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.LinearYoneda

import TauCeti.Algebra.Homology.Homotopy

/-!
# Chain maps from K-projective complexes

A morphism in the derived category from a K-projective complex can be represented by a
chain map. This is the chain-level form of Mathlib's
`CochainComplex.IsKProjective.Qh_map_bijective`, and lets one form mapping cones of derived
morphisms using specified projective models.

A quasi-isomorphism between `ℕ`-graded chain complexes of projective objects is a chain homotopy
equivalence (Mathlib's `ChainComplex.quasiIso_iff_of_projective`), with forward map the given
quasi-isomorphism (`HomotopyEquiv.ofQuasiIsoOfProjective`). So the contravariant functor
`Hom(-, Y)` takes it to a cochain homotopy equivalence, and in particular to a quasi-isomorphism
(`ChainComplex.homotopyEquivalences_linearYonedaFunctor_map_of_projective`,
`ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective`). This is how a map of spaces
inducing isomorphisms on homology with projective chain coefficients is seen to induce
isomorphisms on cohomology with values in every coefficient object.
-/

public section

open CategoryTheory DerivedCategory

namespace CochainComplex.IsKProjective

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

end CochainComplex.IsKProjective

namespace ChainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] {K L : ChainComplex C ℕ}
  [∀ n, Projective (K.X n)] [∀ n, Projective (L.X n)]

/-- A quasi-isomorphism `φ : K ⟶ L` of `ℕ`-graded chain complexes of projective objects, as a chain
homotopy equivalence with forward map `φ` (Mathlib's `ChainComplex.quasiIso_iff_of_projective`). -/
noncomputable def _root_.HomotopyEquiv.ofQuasiIsoOfProjective (φ : K ⟶ L) [QuasiIso φ] :
    HomotopyEquiv K L :=
  let h := (quasiIso_iff_of_projective φ).1 ‹_›
  h.choose.copy (Homotopy.ofEq h.choose_spec)

/-- The forward map of `HomotopyEquiv.ofQuasiIsoOfProjective φ` is `φ`. -/
@[simp]
theorem _root_.HomotopyEquiv.ofQuasiIsoOfProjective_hom (φ : K ⟶ L) [QuasiIso φ] :
    (HomotopyEquiv.ofQuasiIsoOfProjective φ).hom = φ := by
  rw [HomotopyEquiv.ofQuasiIsoOfProjective, HomotopyEquiv.copy_hom]

end ChainComplex
