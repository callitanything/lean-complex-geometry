module

import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrameGerm
import ComplexGeometry.Fibration.DirectImage.RankOne.ProperDirectGerm
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Manifold.Submersion.Kernel
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Topology.Excision.ProperCollapse
public import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrame
public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension
import ComplexGeometry.Fibration.Connected.CodiscreteFibers

/-!
# A local basis at an isolated exceptional value

The central fiber is unrestricted. In the global statement even
surjectivity follows from the generic dimension hypothesis.
The source and target manifolds are in `Type`, as required by the direct-image comparison.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {b : B} {U : Opens B} {c : ℂ → M}

variable [T2Space M]

theorem exists_directFrame_of_proper_punctured [T2Space B] (ho : IsOpenMap p) (hpr : IsProperMap p)
    (hr : ∀ᶠ a in 𝓝[≠] b, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a hd = 1) :
    ∃ U : Opens B, b ∈ U ∧ ∃ s : L.sectionsOn (fiberTube hp.continuous U),
      IsDirectFrame hp s := by
  let : NeBot (𝓝[≠] b) := nhdsNE_neBot_curve b
  obtain ⟨a, hd, hdim⟩ := hr.exists
  have hf : (p ⁻¹' {a}).Nonempty := by
    by_contra hn
    have hempty : ∀ x, p x ≠ a := fun x hx ↦ hn ⟨x, hx⟩
    rw [regularFiberSectionDimension_eq_zero_of_isEmpty hp L a hd hempty] at hdim
    omega
  obtain ⟨x, hx⟩ := hf
  let d : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x
  have hsur : Surjective d := hd x hx
  obtain ⟨e⟩ := nonempty_linearEquiv_ker_prod d hsur
  obtain ⟨U, hbU, s, hs⟩ := exists_nonzero_tube_germ_of_proper e hp hpr hr
  obtain ⟨V, hVU, hbV, t, ht⟩ := exists_directFrame_of_nonzero_germ e hp ho hpr.isClosedMap hr hbU s hs
  exact ⟨V, hbV, t, ht⟩

variable [PreconnectedSpace M]

/-- For a proper holomorphic map from a Hausdorff preconnected complex manifold to a
complex curve, the direct image is a line bundle when the regular fiber section spaces
have dimension one outside a closed discrete set. The manifolds are in `Type` as required
by the direct-image comparison. -/
theorem exists_directImageLine_of_generic_rank_one (hpr : IsProperMap p)
    (hr : ∀ᶠ a in Filter.codiscrete B, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a hd = 1) :
    ∃ A : LineCocycle ℂ B B, Nonempty
      (A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf) := by
  have hsur : Surjective p := surjective_of_generic_rank_one hp hpr.isClosedMap hr
  let : T2Space B := t2Space_of_proper_surjective hpr hsur
  apply (exists_directImageLine_iff hp L).mpr
  intro b
  let : Nonempty B := ⟨b⟩
  let := infinite_curve B
  have ho : IsOpenMap p := isOpenMap_of_surjective_to_curve hp hsur
  exact exists_directFrame_of_proper_punctured hp ho hpr
    (hr.filter_mono (nhdsNE_le_codiscrete b))

end ComplexGeometry.LineCocycle
