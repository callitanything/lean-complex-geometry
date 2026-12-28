module

public import ComplexGeometry.Manifold.Quotient.QuotientModels
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting smooth maps through a local diffeomorphism in different models
-/

public section

open Function Filter
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {𝕜 E F G H I J X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [TopologicalSpace H] [TopologicalSpace I]
  [TopologicalSpace J] [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y]
  [ChartedSpace I Y] [TopologicalSpace Z] [ChartedSpace J Z]
  {A : ModelWithCorners 𝕜 E H} {B : ModelWithCorners 𝕜 F I} {C : ModelWithCorners 𝕜 G J}
  {π : Y → Z} {p : X → Z}

theorem contMDiff_of_lift_models (hπ : IsLocalDiffeomorph B C ∞ π) {f : X → Y}
    (hf : Continuous f) (hc : ContMDiff A C ∞ (π ∘ f)) : ContMDiff A B ∞ f := by
  intro x
  have hd := (hπ (f x)).contMDiffAt_localInverse.comp x hc.contMDiffAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    ((hπ (f x)).localInverse.open_target.mem_nhds (hπ (f x)).localInverse_mem_target)]
    with z hz
  exact ((hπ (f x)).localInverse_left_inv hz).symm

theorem existsUnique_contMDiff_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hc : IsCoveringMap π) (hπ : IsLocalDiffeomorph B C ∞ π)
    (hp : ContMDiff A C ∞ p) {x : X} {y : Y} (he : π y = p x) :
    ∃! f : X → Y, ContMDiff A B ∞ f ∧ f x = y ∧ π ∘ f = p := by
  obtain ⟨f, ⟨hf, hf'⟩, _⟩ := hc.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x y he
  have hh : π ∘ f = p := hf'
  exact ⟨f, ⟨contMDiff_of_lift_models hπ f.continuous (hh.symm ▸ hp), hf, hf'⟩,
    fun g hg ↦ hc.eq_of_comp_eq hg.1.continuous f.continuous (hg.2.2.trans hh.symm)
      x (hg.2.1.trans hf.symm)⟩

theorem isLocalDiffeomorph_of_lift_models (hπ : IsLocalDiffeomorph B C ∞ π)
    (hp : IsLocalDiffeomorph A C ∞ p) {f : X → Y} (hf : Continuous f) (he : π ∘ f = p) :
    IsLocalDiffeomorph A B ∞ f := by
  subst p
  intro x
  have h := hπ (f x)
  have hi := (hp x).comp B Y h.localInverse_isLocalDiffeomorphAt
  apply localDiffeomorphAt_congr_models hi
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with z hz
  exact h.localInverse_left_inv hz

end ComplexGeometry
