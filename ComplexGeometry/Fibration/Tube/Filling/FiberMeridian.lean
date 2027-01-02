module

import ComplexGeometry.AnalyticSet.Meridian.Kernel.IrreducibleMeridian
import ComplexGeometry.Algebra.AbelianGroup.ProjectionOnKernel
import ComplexGeometry.Fibration.Tube.Filling.FilledProjection
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# A meridian generating the kernel of filling an irreducible fiber

Its projection to the punctured base is nonzero. No choice of a local
root of the defining equation is needed.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [ConnectedSpace M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  [ParacompactSpace B] [ContractibleSpace B] (b : B) {V : Opens B}
  (hv : ∀ y, y ∈ V ↔ y ≠ b) (a : V)
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b}))

include hpr hs hv hi a

theorem exists_fiberMeridian_ker_of_irreducible :
    ∃ u ∈ componentMeridians E (p ⁻¹' {b}) (fiberTube hp.continuous V) (p ⁻¹' {b}),
      LinearMap.ker (RationalHomology.map
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(fiberTube hp.continuous V, M)) 1) =
        Submodule.span ℚ {IntegralHomology.toRational (fiberTube hp.continuous V) 1 u} ∧
      RationalHomology.map ((⟨p, hp.continuous⟩ : C(M, B)).restrictPreimage V) 1
        (IntegralHomology.toRational (fiberTube hp.continuous V) 1 u) ≠ 0 := by
  obtain ⟨x, hx⟩ := hs a.val
  have hn : ∃ x, p x ≠ b := ⟨x, hx ▸ (hv a.val).mp a.property⟩
  have hZ := isAnalyticHypersurface_fiber hp hn
  have htube : ∀ y, y ∈ fiberTube hp.continuous V ↔ y ∉ p ⁻¹' {b} := by
    intro y
    change p y ∈ V ↔ p y ∉ ({b} : Set B)
    simpa only [Set.mem_singleton_iff] using hv (p y)
  obtain ⟨u, hu, hk⟩ := hZ.exists_meridian_ker_of_irreducible htube
    (hpr.isCompact_preimage isCompact_singleton) hi
  obtain ⟨_, hz⟩ := surjective_and_exists_projection_ne_zero hp b hv hs a
  exact ⟨u, hu, hk, projection_ne_zero_of_ker_eq_span hk hz⟩

end ComplexGeometry
