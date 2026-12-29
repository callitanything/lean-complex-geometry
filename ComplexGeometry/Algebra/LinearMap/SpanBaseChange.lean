module

public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Column ranks after extending scalars from a principal ideal domain
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module Submodule

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I J : Type*}

private def mapCoordinates (I : Type*) (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] : (I → R) →ₛₗ[algebraMap R S] (I → S) where
  toFun x := algebraMap R S ∘ x
  map_add' x y := funext fun i ↦ map_add _ (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul _ a (x i)

private theorem span_coordinates (v : J → I → R) :
    span S (range fun j ↦ algebraMap R S ∘ v j) =
      span S (mapCoordinates I R S '' (span R (range v) : Set (I → R))) := by
  change span S (range (mapCoordinates I R S ∘ v)) = _
  rw [range_comp]
  exact le_antisymm (span_mono (image_mono subset_span))
    (span_le.mpr (image_span_subset_span _ _))

theorem finrank_span_coordinates [IsDomain R] [IsPrincipalIdealRing R] [IsDomain S]
    [FaithfulSMul R S] [Finite I] [Finite J] (v : J → I → R) :
    finrank S (span S (range fun j ↦ algebraMap R S ∘ v j)) =
      finrank R (span R (range v)) := by
  let E := span R (range v)
  let e := Free.chooseBasis R E
  let w := E.subtype ∘ e
  have hw : LinearIndependent R w := e.linearIndependent.map' _ E.ker_subtype
  have he : span R (range w) = E := by
    unfold w
    rw [range_comp, span_image, e.span_eq, map_subtype_top]
  have hs : LinearIndependent S (fun i ↦ algebraMap R S ∘ w i) :=
    linearIndependent_algebraMap_comp_iff.mpr hw
  rw [span_coordinates, show span R (range v) = span R (range w) from he.symm,
    ← span_coordinates, finrank_span_eq_card hs, finrank_span_eq_card hw]

end ComplexGeometry
