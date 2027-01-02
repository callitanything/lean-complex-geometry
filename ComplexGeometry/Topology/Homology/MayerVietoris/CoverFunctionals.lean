module

import ComplexGeometry.Topology.Homology.MayerVietoris.CoverExact
import ComplexGeometry.Topology.Cohomology.Linear.CompatibleFunctionals
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# Gluing rational periods along an open cover
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open CategoryTheory AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U V : Set X}
  (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)

namespace RationalHomology

include hU hV hc

/-- Local functionals agreeing on the overlap extend to a global one. -/
theorem exists_functional_of_cover (n : ℕ) (b : RationalHomology U n →ₗ[ℚ] ℚ)
    (c : RationalHomology V n →ₗ[ℚ] ℚ)
    (h : b.comp (map (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) n) =
      c.comp (map (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) n)) :
    ∃ a : RationalHomology X n →ₗ[ℚ] ℚ,
      a.comp (map (ContinuousMap.subtypeVal U) n) = b ∧
      a.comp (map (ContinuousMap.subtypeVal V) n) = c := by
  apply exists_common_functional (map (ContinuousMap.subtypeVal U) n)
    (map (ContinuousMap.subtypeVal V) n) b c
  intro u v huv
  obtain ⟨w, hwU, hwV⟩ := (eq_of_cover_iff hU hV hc n u v).mp huv
  have hh := LinearMap.congr_fun h w
  simpa only [LinearMap.comp_apply, hwU, hwV] using hh

/-- A class killed by a projection comes from the pieces if the map on
zeroth homology of the intersection is injective. -/
theorem exists_sum_of_map_eq_zero {A B : Set Y} (ha : IsOpen A) (hb : IsOpen B)
    (hd : A ∪ B = univ) (p : C(X, Y)) (hu : MapsTo p U A) (hv : MapsTo p V B)
    (hi : Function.Injective (map (⟨(hu.inter_inter hv).restrict,
      p.continuous.restrict (hu.inter_inter hv)⟩ : C(↥(U ∩ V), ↥(A ∩ B))) 0))
    (z : RationalHomology X 1) (hz : map p 1 z = 0) :
    ∃ (u : RationalHomology U 1) (v : RationalHomology V 1),
      map (ContinuousMap.subtypeVal U) 1 u + map (ContinuousMap.subtypeVal V) 1 v = z := by
  apply (coverBoundary_eq_zero_iff hU hV hc z).mp
  apply hi
  rw [map_zero, ← coverBoundary_naturality hU hV hc ha hb hd p hu hv z, hz, map_zero]

end RationalHomology

end ComplexGeometry
