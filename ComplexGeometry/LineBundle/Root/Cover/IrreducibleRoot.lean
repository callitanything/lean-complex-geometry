module

public import ComplexGeometry.LineBundle.Root.Presentation.Basic
import ComplexGeometry.LineBundle.Root.Cover.IrreduciblePower
import ComplexGeometry.LineBundle.Section.ScalarSection
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
public import ComplexGeometry.AnalyticSet.AnalyticComponents

/-!
# A root presentation for a function with irreducible zero set
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem exists_reduced_rootPresentation [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [PreconnectedSpace M] {f : M → ℂ} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    (hn : ∃ x, f x ≠ 0)
    (hi : IsIrreducibleAnalyticSubset E (f ⁻¹' {0})) :
    ∃ D : RootPresentation E f, D.IsReduced := by
  let hZ := isAnalyticHypersurface_fiber hf hn
  obtain ⟨L, v, hv⟩ := hZ.exists_reduced_section
  let u : (LineCocycle.trivial E M).sections := LineCocycle.scalarSection ⟨f, hf⟩
  have hu : u ≠ 0 := by
    obtain ⟨x, hx⟩ := hn
    intro h
    have hx' := congrArg (fun t : (LineCocycle.trivial E M).sections ↦ t.val x) h
    change f x = 0 at hx'
    exact hx hx'
  have hz : ∀ x, u.val x = 0 ↔ x ∈ f ⁻¹' {0} := by
    intro x
    rfl
  obtain ⟨n, hn', e, he⟩ := LineCocycle.exists_powerIso_of_irreducible hZ hi hv hu hz
  let t : (L.power n).sections := ⟨e.symm.hom.val,
    (L.power n).mem_hom_trivial_iff.mp e.symm.hom.property⟩
  refine ⟨⟨M, L, v, n, hn', t, ?_, ?_⟩, hv⟩
  · exact e.symm.ne_zero
  · intro x
    have hx := congrArg (fun w : (LineCocycle.trivial E M).sections ↦ w.val x) he
    simp only [LineCocycle.Hom.mapSections_apply, LineCocycle.powSection_apply] at hx
    change v.val x ^ n / (e.hom.val x)⁻¹ = f x
    rw [div_inv_eq_mul, mul_comm]
    change e.hom.val x * v.val x ^ n = f x at hx
    exact hx

end ComplexGeometry
