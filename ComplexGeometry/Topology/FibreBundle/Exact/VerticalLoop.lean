module

public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz

/-!
# A cycle with zero projection has a representative with null-homotopic projection
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [PathConnectedSpace X] [PathConnectedSpace B]
  {p : C(X, B)} {x : X} {b : B}

theorem exists_vertical_loop_of_map_eq_zero (hx : p x = b)
    (hs : Surjective (FundamentalGroup.mapOfEq p hx))
    {z : FirstHomology X} (hz : FirstHomology.map p z = 0) :
    ∃ g : FundamentalGroup X x, (hurewicz x g).toAdd = z ∧
      FundamentalGroup.mapOfEq p hx g = 1 := by
  obtain ⟨g, hg⟩ := (isAbelianization_hurewicz x).surjective (Multiplicative.ofAdd z)
  have hg' : (hurewicz x g).toAdd = z := congrArg Multiplicative.toAdd hg
  have he : (hurewicz b (FundamentalGroup.mapOfEq p hx g)).toAdd = 0 := by
    rw [← hurewicz_mapOfEq x p hx g, hg', hz]
  have hc : FundamentalGroup.mapOfEq p hx g ∈ commutator (FundamentalGroup B b) := by
    rw [← (isAbelianization_hurewicz b).ker_eq]
    change hurewicz b (FundamentalGroup.mapOfEq p hx g) = 1
    exact congrArg Multiplicative.ofAdd he
  rw [← map_commutator_of_surjective hs] at hc
  obtain ⟨k, hk, hfk⟩ := hc
  rw [← (isAbelianization_hurewicz x).ker_eq] at hk
  change hurewicz x k = 1 at hk
  refine ⟨g * k⁻¹, ?_, ?_⟩
  · simp [map_mul, hk, hg']
  · simp [map_mul, hfk]

end ComplexGeometry
