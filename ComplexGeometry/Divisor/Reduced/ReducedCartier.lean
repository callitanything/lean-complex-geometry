module

import ComplexGeometry.AnalyticSet.Component.HypersurfacePieces
public import ComplexGeometry.Divisor.Equation.CartierEquations
public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic

/-!
# Reduced Cartier equations for an analytic hypersurface

Locally, the ideal of the support has a single generator throughout a
neighborhood. The comparison of two generators supplies the transition units.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem IsReducedEquationAt.congr (hf : IsReducedEquationAt E Z f x)
    (he : f =ᶠ[𝓝 x] g) : IsReducedEquationAt E Z g x := by
  refine ⟨hf.regular.congr_of_eventuallyEq he.symm, ?_, ?_, ?_⟩
  · exact (hf.nonzero.and_eventually he).mono (fun y hy ↦ hy.2 ▸ hy.1)
  · filter_upwards [hf.support, he] with y hy hfg
    simpa only [hfg] using hy
  · intro k hk hkZ
    obtain ⟨q, hq, hqeq⟩ := hf.divides k hk hkZ
    refine ⟨q, hq, ?_⟩
    filter_upwards [hqeq, he] with y hy hfg
    simpa only [Pi.mul_apply, ← hfg] using hy

theorem IsAnalyticHypersurface.exists_reduced_equation (h : IsAnalyticHypersurface E Z)
    (x : M) : ∃ g : M → ℂ, ∀ᶠ y in 𝓝 x, IsReducedEquationAt E Z g y := by
  let l : M → Unit := fun _ ↦ ()
  have hl : ∀ y ∈ hypersurfaceRegularLocus E Z, ∀ᶠ z in 𝓝 y,
      z ∈ hypersurfaceRegularLocus E Z → l z = l y := by
    intro y hy
    exact Filter.Eventually.of_forall (by simp [l])
  have hpiece : hypersurfacePiece E Z l () = Z := by
    ext y
    constructor
    · intro hy
      rw [← h.iUnion_piece hl]
      exact mem_iUnion.mpr ⟨(), hy⟩
    · intro hy
      have hy' : y ∈ ⋃ i, hypersurfacePiece E Z l i := (h.iUnion_piece hl).symm ▸ hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy'
      cases i
      exact hi
  obtain ⟨u, B, hB, he⟩ := h.exists_piece_equations hl x
  refine ⟨u (), ?_⟩
  filter_upwards [he] with y hy
  simpa only [hpiece] using (hy.2 ()).2

theorem IsAnalyticHypersurface.exists_reduced_cartier (h : IsAnalyticHypersurface E Z) :
    ∃ D : CartierEquations E M M, ∀ i x, x ∈ D.domain i →
      IsReducedEquationAt E Z (D.equation i) x := by
  classical
  have hex (i : M) : ∃ (g : M → ℂ) (U : Opens M), i ∈ U ∧
      ∀ x ∈ U, IsReducedEquationAt E Z g x := by
    obtain ⟨g, hg⟩ := h.exists_reduced_equation i
    obtain ⟨W, hW, hWo, hiW⟩ := mem_nhds_iff.mp hg
    exact ⟨g, ⟨W, hWo⟩, hiW, fun x hx ↦ hW hx⟩
  choose g U hmem hreg using hex
  let D : CartierEquations E M M := {
    domain := U
    indexAt := id
    mem_domain := hmem
    equation := g
    regular := fun i x hx ↦ (hreg i x hx).regular
    nonzero := fun i x hx ↦ (hreg i x hx).nonzero
    agree := fun i j x hi hj ↦ (hreg i x hi).associated (hreg j x hj) }
  exact ⟨D, fun i x hx ↦ hreg i x hx⟩

end ComplexGeometry
