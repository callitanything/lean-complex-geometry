module

public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Transporting surjectivity to the first integral homology group

Only path connectivity of the target is needed for the Hurewicz step.
The rank inequality uses no finite generation.
-/

public section

open Function

namespace ComplexGeometry

universe u

variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B] {p : C(X, B)}

/-- Apply degree-one Hurewicz on the target and naturality on the source. -/
theorem surjective_firstHomology_map_of_fundamentalGroup [PathConnectedSpace B] {x : X}
    (hs : Surjective (FundamentalGroup.map p x)) : Surjective (FirstHomology.map p) := by
  intro y
  obtain ⟨g, hg⟩ := (isAbelianization_hurewicz (p x)).surjective (Multiplicative.ofAdd y)
  obtain ⟨a, ha⟩ := hs g
  refine ⟨(hurewicz x a).toAdd, ?_⟩
  rw [hurewicz_map, ha, hg]
  rfl

/-- Precomposition detects characters of the first integral homology group. -/
theorem injective_firstHomology_precomp (A : Type*) [AddCommGroup A]
    (hs : Surjective (FirstHomology.map p)) :
    Injective (fun f : FirstHomology B →+ A ↦ f.comp (FirstHomology.map p)) := by
  intro f g h
  ext y
  obtain ⟨x, rfl⟩ := hs y
  exact DFunLike.congr_fun h x

/-- The extended rank comparison, also for groups of infinite rank. -/
theorem firstBettiNumber_le_of_surjective_firstHomology (hs : Surjective (FirstHomology.map p)) :
    firstBettiNumber B ≤ firstBettiNumber X := by
  let j : IntegralHomology X 1 →ₗ[ℤ] IntegralHomology B 1 :=
    { toFun := FirstHomology.map p
      map_add' := (FirstHomology.map p).map_add
      map_smul' := by
        intro c x
        change (FirstHomology.map p) ((inferInstance : Module ℤ (IntegralHomology X 1)).smul c x) =
          (inferInstance : Module ℤ (IntegralHomology B 1)).smul c ((FirstHomology.map p) x)
        rw [int_smul_eq_zsmul, int_smul_eq_zsmul]
        exact (FirstHomology.map p).map_zsmul c x }
  exact Cardinal.toENat.monotone (LinearMap.rank_le_of_surjective j hs)

end ComplexGeometry
