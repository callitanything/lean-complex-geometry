module

public import ComplexGeometry.AnalyticSet.Equation.PieceEquations
import ComplexGeometry.AnalyticSet.Equation.ReducedSimpleEquation
public import Mathlib.Topology.LocallyFinite
public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation

/-!
# Closures of locally labeled regular parts form a locally finite family

The label set is arbitrary. Labels never used on the regular locus
give the empty hypersurface and a unit as its reduced equation.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ}
variable {I : Type*} {l : M → I}
  (h : IsAnalyticHypersurface E Z)
  (hl : ∀ y ∈ hypersurfaceRegularLocus E Z, ∀ᶠ z in 𝓝 y,
    z ∈ hypersurfaceRegularLocus E Z → l z = l y)

include h hl

theorem IsAnalyticHypersurface.exists_piece_equations (x : M) :
    ∃ (u : I → M → ℂ) (B : Set I), B.Finite ∧
      ∀ᶠ y in 𝓝 x, (y ∈ Z ↔ ∃ i, y ∈ hypersurfacePiece E Z l i) ∧
        ∀ i, (y ∈ hypersurfacePiece E Z l i → i ∈ B) ∧
          IsReducedEquationAt E (hypersurfacePiece E Z l i) (u i) y := by
  obtain ⟨u, B, hB, he⟩ := h.exists_piece_equations_in_chart hl x
  refine ⟨fun i ↦ u i ∘ chartAt E x, B, hB, ?_⟩
  filter_upwards [he, he.eventually_nhds,
    (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hnear hsource
  refine ⟨?_, ?_⟩
  · constructor
    · intro hyZ
      obtain ⟨i, hi⟩ := hy.1.mp hyZ
      exact ⟨i, (hy.2 i).1.mp hi⟩
    · rintro ⟨i, hi⟩
      exact hy.1.mpr ⟨i, (hy.2 i).1.mpr hi⟩
  · intro i
    obtain ⟨heq, hbound, ha, hsq⟩ := hy.2 i
    refine ⟨fun hi ↦ hbound (heq.mpr hi), ?_⟩
    apply IsReducedEquationAt.of_chart hsource ha hsq
    filter_upwards [hnear] with z hz
    exact (hz.2 i).1.symm

theorem IsAnalyticHypersurface.iUnion_piece :
    (⋃ i, hypersurfacePiece E Z l i) = Z := by
  ext x
  obtain ⟨u, B, hB, he⟩ := h.exists_piece_equations hl x
  simpa only [Set.mem_iUnion] using he.self_of_nhds.1.symm

theorem IsAnalyticHypersurface.piece (i : I) :
    IsAnalyticHypersurface E (hypersurfacePiece E Z l i) := by
  intro x
  obtain ⟨u, B, hB, he⟩ := h.exists_piece_equations hl x
  have hr := (he.self_of_nhds.2 i).2
  exact ⟨u i, hr.regular, hr.nonzero, hr.support⟩

theorem IsAnalyticHypersurface.locallyFinite_piece :
    LocallyFinite (hypersurfacePiece E Z l) := by
  intro x
  obtain ⟨u, B, hB, he⟩ := h.exists_piece_equations hl x
  let W : Set M := {y | ∀ i, y ∈ hypersurfacePiece E Z l i → i ∈ B}
  have hW : W ∈ 𝓝 x := by
    filter_upwards [he] with y hy i hi
    exact (hy.2 i).1 hi
  refine ⟨W, hW, hB.subset ?_⟩
  rintro i ⟨y, hyi, hyW⟩
  exact hyW i hyi

end ComplexGeometry
