module

import ComplexGeometry.Surface.ProjectivePlane.BasePoint
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine

/-!
# Coordinates from a basis of three sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem independent_affine_equations (b : Basis (Fin 3) ℂ H.sections) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a z : ℂ) :
    b j - a • b i ≠ 0 ∧ ∀ c : ℂ, b k - z • b i ≠ c • (b j - a • b i) := by
  constructor
  · intro he
    have hh := congrArg (fun u ↦ b.repr u j) he
    simp [hij.symm] at hh
  · intro c he
    have hh := congrArg (fun u ↦ b.repr u k) he
    simp [hik.symm,hjk.symm] at hh

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
include hu hp

theorem basis_values_ne_zero (b : Basis (Fin 3) ℂ H.sections) (x : M) :
    (fun j ↦ (b j).val x) ≠ 0 := by
  intro he
  have h (j : Fin 3) : (b j).val x = 0 := congrFun he j
  have ht (c : ℂ) : b 1 ≠ c • b 0 := by
    intro hh
    have hz := congrArg (fun u ↦ b.repr u 1) hh
    simp at hz
  obtain ⟨a,z,hz⟩ := exists_linear_combination_of_common_zero hu hp (b.ne_zero 0)
    ht (h 0) (h 1) (h 2)
  have hh := congrArg (fun u ↦ b.repr u 2) hz
  simp at hh

end ComplexGeometry.LineCocycle
