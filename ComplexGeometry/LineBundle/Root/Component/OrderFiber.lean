module

import ComplexGeometry.LineBundle.Root.Component.OrderAlong
import ComplexGeometry.Fibration.BaseChange.Root.RootBaseParameter
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# The order of the root line on the central fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) [ConnectedSpace X] [Nontrivial B]
  {t : B → ℂ} (ht : Topology.IsOpenEmbedding t) (hb : t b = 0)

include hp hpr hc ht hb in
theorem RootPresentation.dvd_of_isSectionAlong_fiber (D : RootPresentation E (t ∘ p))
    {k : ℕ} {w : X → ℂ} (hw : (D.line.power k).IsSectionAlong (p ⁻¹' {b}) w)
    (h : ∃ x ∈ p ⁻¹' {b}, w x ≠ 0) : D.multiplicity ∣ k := by
  have hs : Surjective p := fun z ↦ (hc z).nonempty
  have ho := isOpenMap_of_surjective_to_curve hp hs
  obtain ⟨hconn,hc',-⟩ := D.connected_of_base_parameter hpr ho hc ht hb
  let : ConnectedSpace D.Cover := hconn
  have hk := D.isProperMap_projection.isCompact_preimage
    (hpr.isCompact_preimage (isCompact_singleton (x := b)))
  have hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (p ∘ D.projection) :=
    hp.comp D.isLocalDiffeomorph_projection.contMDiff
  have hz : ∃ r, (p ∘ D.projection) r ≠ b := by
    obtain ⟨c,hcb⟩ := exists_ne b
    obtain ⟨r,hr⟩ := (hs.comp D.surjective_projection) c
    exact ⟨r,hr.trans_ne hcb⟩
  exact Root.dvd_of_isSectionAlong D.frame D.positive D.nonzero
    (isAnalyticHypersurface_fiber hg hz) hk hc' hw h

end ComplexGeometry
