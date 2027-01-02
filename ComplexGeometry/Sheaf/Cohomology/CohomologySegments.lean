module

import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
public import TauCeti.LinearAlgebra.Exact
public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# Finiteness and vanishing from exact cohomology segments
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
  (hS : S.ShortExact)

theorem cohomology_segment {A B C : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    {u : A →ₗ[ℂ] B} {v : B →ₗ[ℂ] C} (h : Function.Exact u v)
    {P : Prop} (ha : FiniteDimensional ℂ A ∧ (P → Subsingleton A))
    (hc : FiniteDimensional ℂ C ∧ (P → Subsingleton C)) :
    FiniteDimensional ℂ B ∧ (P → Subsingleton B) := by
  let := ha.1
  let := hc.1
  refine ⟨h.moduleFinite,?_⟩
  intro hp
  have hz (b : B) : b = 0 := by
    obtain ⟨a,rfl⟩ := (h b).mp ((hc.2 hp).elim _ _)
    rw [(ha.2 hp).elim a 0,map_zero]
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

include hS in
theorem cohomology_middle_of_shortExact (q : ℕ)
    (ha : FiniteDimensional ℂ (moduleCohomology S.X₁ q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology S.X₁ q)))
    (hc : FiniteDimensional ℂ (moduleCohomology S.X₃ q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology S.X₃ q))) :
    FiniteDimensional ℂ (moduleCohomology S.X₂ q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology S.X₂ q)) :=
  cohomology_segment (moduleCohomologyMap_exact hS q) ha hc

include hS in
theorem cohomology_left_of_shortExact
    (hb : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₂ q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology S.X₂ q)))
    (hc : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₃ q) ∧
      (1 ≤ q → Subsingleton (moduleCohomology S.X₃ q))) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology S.X₁ q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology S.X₁ q)) := by
  cases q with
  | zero =>
    let := (hb 0).1
    exact ⟨FiniteDimensional.of_injective _ (moduleCohomologyMap_injective_zero hS),
      fun h ↦ by omega⟩
  | succ q =>
    exact cohomology_segment (moduleCohomologyδ_exact hS q)
      ⟨(hc q).1,fun h ↦ (hc q).2 (by omega)⟩ (hb (q+1))

end ComplexGeometry
