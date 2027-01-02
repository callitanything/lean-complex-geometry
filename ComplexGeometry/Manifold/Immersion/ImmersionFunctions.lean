module

import ComplexGeometry.Manifold.Immersion.ImmersionRetraction
import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.Manifold.Function.Basic
import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# Local extension of functions along a holomorphic embedding
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

theorem exists_extension_of_immersion (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
    (he : Topology.IsEmbedding i) {b : B} (hd : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b))
    {U : Opens M} (hx : i b ∈ U) {W : Opens B} (hb : b ∈ W) (s : HolomorphicFunction F W) :
    ∃ V : Opens M, V ≤ U ∧ i b ∈ V ∧
      ∃ t : HolomorphicFunction E V, ∀ y : W, ∀ h : i y ∈ V, t ⟨i y,h⟩ = s y := by
  obtain ⟨r,hr,hrd,hri⟩ := exists_local_leftInverse_of_injective_mfderiv hi hd
  obtain ⟨g,hg,hgd⟩ := exists_local_representative s
  have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ r) (i b) :=
    (hgd _ (hr.symm ▸ hb)).comp _ hrd
  change ∀ᶠ z in 𝓝 b, r (i z) = z at hri
  rw [he.isInducing.nhds_eq_comap,eventually_comap] at hri
  have h₂ := (eventually_contMDiffAt_scalar h₁).and
    (hri.and (show ∀ᶠ x in 𝓝 (i b), x ∈ U from U.isOpen.mem_nhds hx))
  obtain ⟨S,hS,ho,hxS⟩ := mem_nhds_iff.mp h₂
  let V : Opens M := ⟨S,ho⟩
  let t : HolomorphicFunction E V :=
    ⟨fun y ↦ g (r y.val), fun y ↦ (contMDiffAt_subtype_iff (f := g ∘ r)).mpr (hS y.2).1⟩
  refine ⟨V,fun _ hz ↦ (hS hz).2.2,hxS,t,?_⟩
  intro y hy
  have hv : r (i y) = y.val := (hS hy).2.1 y.val rfl
  change g (r (i y)) = _
  rw [hv,hg]

end ComplexGeometry
