module

import ComplexGeometry.Sheaf.Module.Local.GeneratorRemoval
public import ComplexGeometry.Sheaf.Module.Local.GeneratorRelations

/-!
# Minimal local generators of a finite-type holomorphic sheaf
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer Oka.Stein.Thickening
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

/-- Minimize the number of generators over all open neighborhoods. -/
theorem exists_minimal_generators (h : N.IsFiniteType) (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (s : I → onOpen N U),
      Generates N s ∧ MinimalAt s x := by
  classical
  let P (n : ℕ) := ∃ U : Opens X, x ∈ U ∧ ∃ (I : Type) (hI : Fintype I)
    (s : I → onOpen N U), Generates N s ∧ @Fintype.card I hI = n
  have hex : ∃ n, P n := by
    obtain ⟨U, hx, I, hI, s, hs⟩ := Oka.Stein.Thickening.generating h x
    exact ⟨@Fintype.card I hI, U, hx, I, hI, s, hs, rfl⟩
  obtain ⟨U, hxU, I, hI, s, hs, hcard⟩ := Nat.find_spec hex
  let : Fintype I := hI
  refine ⟨U, hxU, I, hI, s, hs, ?_⟩
  intro V e hxV f hf j
  by_contra hj
  obtain ⟨W, i, hxW, hgen⟩ := generates_omit_near hs e hxV hf j hj
  have hlt : Fintype.card {i : I // i ≠ j} < Fintype.card I :=
    Fintype.card_subtype_lt (x := j) (by simp)
  have hle := Nat.find_min' hex (show P (Fintype.card {i : I // i ≠ j}) from
    ⟨W, hxW, {i : I // i ≠ j}, inferInstance, _, hgen, rfl⟩)
  rw [← hcard] at hle
  exact (not_lt_of_ge hle) hlt

end HolomorphicModule

end ComplexGeometry
