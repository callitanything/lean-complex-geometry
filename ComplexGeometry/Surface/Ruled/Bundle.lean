module

public import ComplexGeometry.Surface.Ruled.TubeProduct
public import ComplexGeometry.Manifold.FibreBundle.TubeProduct

/-!
# A proper submersion with rational fibres is a holomorphic sphere bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable [T2Space M] [T2Space B]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})

include hp hpr hd hf in
/-- The embedding of each rational fibre can be chosen independently.
Neither a section nor compactness of the base is required. -/
theorem isHolomorphicFibreBundle_of_rational_fibres (d : finrank ℂ E = 2) :
    IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p := by
  have hs : Surjective p := by
    intro b
    obtain ⟨i,_,hr⟩ := hf b
    exact ⟨i RiemannSphere.infinity,hr.le (mem_range_self _)⟩
  refine ⟨hp,hs,fun b ↦ ?_⟩
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
    (d.trans (by simp [finrank_prod]))
  obtain ⟨U,hb,_,a,ha⟩ := exists_rational_fibreTube_product hp hpr hd hf e b
  obtain ⟨x,hx⟩ := hs b
  have hn : Nonempty (fibreTube hp.continuous U) :=
    ⟨⟨x,show p x ∈ U from hx.symm ▸ hb⟩⟩
  exact ⟨U,U.isOpen,hb,exists_partialDiffeomorph_of_fibreTube_product hp.continuous hn a ha⟩

end ComplexGeometry
