/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ShortComplex/Colimit.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Homology and exact colimits

Mathlib shows that homology of short complexes in an abelian category commutes with colimits of
every shape whose colimits are exact (an instance of
`Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible`), and that taking
the short complex of a homological complex at one degree preserves all existing colimits. This
file deduces that homology of homological complexes commutes with such colimits, and reads off
quasi-isomorphisms out of a coproduct, coproducts of quasi-isomorphisms and, more generally,
colimits of quasi-isomorphisms.

## Main results

* `TauCeti.homologicalComplexHomologyFunctor_preservesColimitsOfShape`: homology of homological
  complexes preserves colimits of any exact shape.
* `TauCeti.quasiIsoAt_sigmaDesc_iff`: a map out of a coproduct is a quasi-isomorphism in a degree
  exactly when its restrictions exhibit the homology of the target as the coproduct of the
  homologies of the summands.
* `TauCeti.quasiIsoAt_sigmaMap_iff`: a coproduct of maps is a quasi-isomorphism in a degree exactly
  when every map is.
* `TauCeti.quasiIso_of_isColimit`: a morphism of colimits of diagrams of homological complexes
  induced by an objectwise quasi-isomorphism is a quasi-isomorphism.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe w w' u' v'

variable {C : Type u'} [Category.{v'} C] [Abelian C]
variable {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
variable {I : Type*} (c : ComplexShape I) (q : I)

/-- Homology in any degree of a homological complex preserves colimits of any exact shape. -/
instance homologicalComplexHomologyFunctor_preservesColimitsOfShape :
    PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor C c q) := by
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso C c q).symm

section Coproduct

variable {β : Type w} [HasColimitsOfShape (Discrete β) C] [HasExactColimitsOfShape (Discrete β) C]
  {c q} {K : β → HomologicalComplex C c} {L : HomologicalComplex C c}

end Coproduct

section Diagram

variable {c} {F G : J ⥤ HomologicalComplex C c}

end Diagram

end TauCeti
