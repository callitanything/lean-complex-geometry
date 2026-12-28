/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/EulerCharacteristic/Finite.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Category.FGModuleCat.Finrank
public import TauCeti.Algebra.Category.FGModuleCat.Homology
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.EulerCharacteristic.Basic

import TauCeti.Algebra.Homology.EulerCharacteristic.ComplexShape
import TauCeti.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.CategoryTheory.Abelian.Images

/-!
# Euler--Poincaré for complexes of finitely generated modules

Mathlib defines the Euler characteristic of a homological complex using `finsum`.  That definition
is intentionally total: it returns zero when the summand has infinite support, and `finrank`
itself is the natural-number conversion of `Module.rank`, so it returns zero for modules of
infinite rank.  This file identifies those totalized definitions with honest finite sums for
bounded cochain complexes of finitely generated modules, and proves that the term and homology
Euler characteristics agree.

The coefficient ring `R` is Noetherian and satisfies the rank-nullity theorem (`HasRankNullity`).
This covers division rings, where finrank is dimension, and Noetherian commutative domains such as
`ℤ`, where finrank is the rank of the free part of a finitely generated abelian group, so that
torsion in the terms or in the homology contributes nothing.  Noetherianity keeps the homology
finitely generated, and rank-nullity makes finrank additive on short exact sequences.

Finite generation is encoded either by taking the original complex in `FGModuleCat R`, with the
characteristics evaluated after applying the forgetful functor to `ModuleCat R` as required by
Mathlib's definitions, or by an explicit hypothesis on the terms of a complex in `ModuleCat R`.
Finite generation ensures that every term and every homology object has finite rank, without
requiring freeness, and boundedness is retained as explicit lower and upper bounds.  Thus neither
possible junk value is used in the Euler--Poincaré identity.

## Main results

* `HomologicalComplex.eulerChar_forgetFG_eq_sum_finrank`: Mathlib's term Euler characteristic is
  the finite sum over any finite set containing the bounding interval.
* `HomologicalComplex.homologyEulerChar_forgetFG_eq_sum_finrank`: Mathlib's homology Euler
  characteristic is the corresponding finite sum of the homology finranks in `FGModuleCat R`.
* `HomologicalComplex.eulerChar_forgetFG_eq_homologyEulerChar`: the Euler--Poincaré identity for a
  bounded complex in `FGModuleCat R`, in Mathlib's Euler-characteristic API.
* `HomologicalComplex.eulerChar_forgetFG_eq_homologyEulerChar_of_finset`: the same identity for a
  complex of arbitrary shape vanishing outside a finite set.
* `CochainComplex.eulerChar_eq_homologyEulerChar` and
  `HomologicalComplex.eulerChar_eq_homologyEulerChar_of_finset`: the same identities for a
  complex in `ModuleCat R` whose terms are finitely generated.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Sections 1.3 and 1.6.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Proposition 6.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

section Ring

variable {R : Type u} [Ring R] [Nontrivial R]

/-- The finrank support of a complex of modules vanishing outside `s` is contained in `s`. -/
lemma finrankSupport_X_subset_of_isZero {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c)
    (s : Finset ι) (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) :
    GradedObject.finrankSupport K.X ⊆ s := by
  rw [GradedObject.finrankSupport_subset_iff]
  intro i hi
  exact ModuleCat.finrank_eq_zero_of_isZero (hs i (fun h ↦ hi (Finset.mem_coe.2 h)))

/-- The finrank support of the homology of a complex of modules vanishing outside `s` is contained
in `s`. -/
lemma finrankSupport_homology_subset_of_isZero {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c)
    (s : Finset ι) (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) :
    GradedObject.finrankSupport (fun i ↦ K.homology i) ⊆ s := by
  rw [GradedObject.finrankSupport_subset_iff]
  intro i hi
  exact ModuleCat.finrank_eq_zero_of_isZero
    ((K.sc i).isZero_homology_of_isZero_X₂ (hs i (fun h ↦ hi (Finset.mem_coe.2 h))))

end Ring

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- Forgetting an `FGModuleCat` complex before taking homology does not change homology finrank. -/
@[simp]
theorem finrank_homology_forget {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (FGModuleCat.{v} R) c) (i : ι) :
    Module.finrank R
      ((((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj
        K).homology i) =
      Module.finrank R (K.homology i) :=
  ((K.sc i).mapHomologyIso
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R))).toLinearEquiv.finrank_eq.trans
    (FGModuleCat.finrank_forget₂_obj (K.homology i))

/-- **Euler--Poincaré for a finitely supported complex of finitely generated modules of arbitrary
shape**, in Mathlib's `HomologicalComplex.eulerChar` API. Over a Noetherian ring with the
rank-nullity property (such as a division ring or `ℤ`), the term and homology Euler
characteristics agree for any complex in `FGModuleCat R` vanishing outside a finite set. -/
theorem eulerChar_forgetFG_eq_homologyEulerChar_of_finset {ι : Type*} {c : ComplexShape ι}
    [HasRankNullity.{v} R] [c.EulerCharSigns]
    (K : HomologicalComplex (FGModuleCat.{v} R) c) (s : Finset ι)
    (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) :
    eulerChar (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj K) =
      homologyEulerChar
        (((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj K) := by
  have hsF : ∀ i : ι, i ∉ s →
      IsZero ((((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex c).obj
        K).X i) := fun i hi ↦
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map_isZero (hs i hi)
  rw [eulerChar_eq_sum_finSet_of_finrankSupport_subset _ s
        (finrankSupport_X_subset_of_isZero _ s hsF),
      homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ s
        (finrankSupport_homology_subset_of_isZero _ s hsF)]
  have h := K.sum_χ_smul_obj_X_eq_sum_χ_smul_obj_homology
    (TauCeti.AbelianK0.AdditiveInvariant.finrank R) s hs
  simpa only [Functor.mapHomologicalComplex_obj_X, FGModuleCat.finrank_forget₂_obj,
    finrank_homology_forget, TauCeti.AbelianK0.AdditiveInvariant.finrank_obj, smul_eq_mul] using h

/-- **Euler--Poincaré for a finitely supported complex in `ModuleCat R` of arbitrary shape.**
Over a Noetherian ring with the rank-nullity property (such as a division ring or `ℤ`), a complex
of `R`-modules vanishing outside a finite set `s` whose terms in `s` are finitely generated has the
same `eulerChar` and `homologyEulerChar`. -/
theorem eulerChar_eq_homologyEulerChar_of_finset {ι : Type*} {c : ComplexShape ι}
    [HasRankNullity.{v} R] [c.EulerCharSigns]
    (K : HomologicalComplex (ModuleCat.{v} R) c) (s : Finset ι)
    (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) (hK : ∀ i ∈ s, Module.Finite R (K.X i)) :
    K.eulerChar = K.homologyEulerChar := by
  let F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  have hFG := (ModuleCat.isFG R).prop_of_mem_or_isZero hs
    fun i hi ↦ (ModuleCat.isFG_iff _).2 (hK i hi)
  have hall : ∀ i : ι, Module.Finite R (K.X i) := fun i ↦ (ModuleCat.isFG_iff _).1 (hFG i)
  let L : HomologicalComplex (FGModuleCat.{v} R) c :=
    K.liftObjectProperty (ModuleCat.isFG R) hFG
  let e : (F.mapHomologicalComplex c).obj L ≅ K := K.liftFGModuleCatIso hall
  have hsL : ∀ i : ι, i ∉ s → IsZero (L.X i) := fun i hi ↦
    IsZero.of_full_of_faithful_of_isZero F (L.X i) (hs i hi)
  rw [← eulerChar_eq_of_iso e, ← homologyEulerChar_eq_of_iso e]
  exact L.eulerChar_forgetFG_eq_homologyEulerChar_of_finset s hsL

section CochainComplex

variable (K : CochainComplex (FGModuleCat.{v} R) ℤ)

end CochainComplex

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [Ring R] [IsNoetherianRing R] [HasRankNullity.{v} R]

end CochainComplex
