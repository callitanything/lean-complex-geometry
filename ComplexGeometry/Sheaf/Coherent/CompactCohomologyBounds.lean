module

import ComplexGeometry.Sheaf.Cohomology.CohomologySegments
import ComplexGeometry.Sheaf.Support.FiniteSupport
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic

/-!
# Cohomology on finite supports and additivity through degree one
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

variable {A B : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

theorem cohomology_bounds_of_iso (e : A ≅ B) (q : ℕ)
    (h : FiniteDimensional ℂ (moduleCohomology A q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology A q))) :
    FiniteDimensional ℂ (moduleCohomology B q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology B q)) := by
  let := h.1
  let i := moduleCohomologyEquiv q e
  exact ⟨FiniteDimensional.of_injective _ i.symm.injective,
    fun hq ↦ i.toEquiv.subsingleton_congr.mp (h.2 hq)⟩

theorem cohomology_of_finite_stalk_support [T1Space X] {Z : Set X} (hz : Z.Finite)
    (h : ∀ x ∉ Z, Subsingleton (moduleStalk A x))
    (hf : ∀ x ∈ Z, FiniteDimensional ℂ (moduleStalk A x)) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology A q) ∧
      (1 ≤ q → Subsingleton (moduleCohomology A q)) := by
  have hd := hasDiscreteStalkSupport_of_finite hz h
  cases q with
  | zero =>
    let := hz.fintype
    let : ∀ x : Z, FiniteDimensional ℂ (moduleStalk A x.val) := fun x ↦ hf _ x.property
    exact ⟨FiniteDimensional.of_injective _ (hd.germsEquiv h).injective,fun hq ↦ by omega⟩
  | succ n =>
    let := hd.subsingleton_moduleCohomology n
    exact ⟨inferInstance,fun _ ↦ inferInstance⟩

include hS in
theorem moduleEulerChar_add_of_cohomology_bounds
    (ha : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₁ q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology S.X₁ q)))
    (hc : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₃ q) ∧
      (2 ≤ q → Subsingleton (moduleCohomology S.X₃ q))) :
    moduleEulerChar S.X₂ = moduleEulerChar S.X₁ + moduleEulerChar S.X₃ := by
  have hb := fun q ↦ cohomology_middle_of_shortExact hS q (ha q) (hc q)
  rw [moduleEulerChar_eq_index01 (fun q ↦ (hb q).2),
    moduleEulerChar_eq_index01 (fun q ↦ (ha q).2),
    moduleEulerChar_eq_index01 (fun q ↦ (hc q).2)]
  let := (ha 0).1
  let := (ha 1).1
  let := (hb 0).1
  let := (hb 1).1
  let := (hc 0).1
  let := (hc 1).1
  apply moduleIndex01_add_of_surjective hS
  intro z
  exact (moduleCohomologyMap_exact_δ hS 1 z).mp (((ha 2).2 le_rfl).elim _ _)

end ComplexGeometry
