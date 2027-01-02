module

import ComplexGeometry.Surface.Elliptic.Discriminant.DiscriminantRootTube
import ComplexGeometry.Manifold.Chart.SimplyConnectedChart
import ComplexGeometry.Fibration.RegularValue.CodiscreteRegular
public import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant
import ComplexGeometry.Fibration.BaseChange.Tube.TubeRoot
import ComplexGeometry.Surface.Elliptic.Equality.SmoothSupportPrimitive

/-!
# A smooth fiber support prevents a discriminant zero
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)

/-- The comparison uses injectivity on neighboring fibers only. The central
support may carry any positive geometric multiplicity. -/
theorem discriminant_ne_zero_of_regularLocus (b : B)
    (hr : hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b}) :
    D.discriminant.val b ≠ 0 := by
  let i := D.R.indexAt b
  have hi : b ∈ D.R.domain i := D.R.mem_domain b
  have hd : ∀ᶠ z in 𝓝[≠] b, ∀ x, p x = z → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (eventually_regularValue_curve f.holomorphic f.proper.isClosedMap) b
  have h := eventually_nhdsWithin_iff.mp hd
  obtain ⟨V,hV,hVo,hbV⟩ := mem_nhds_iff.mp h
  obtain ⟨U,hb,hsub,hsc⟩ := exists_simplyConnected_open
    (((D.R.domain i).isOpen.inter (chartAt ℂ b).open_source).inter hVo)
    (show b ∈ _ from ⟨⟨hi,mem_chart_source ℂ b⟩,hbV⟩)
  have hu : (U : Set B) ⊆ (chartAt ℂ b).source := fun _ hz ↦ (hsub hz).1.2
  have hU : IsConnected (U : Set B) := isConnected_iff_connectedSpace.mpr inferInstance
  have hs := irreducible_fiber_of_regularLocus f.holomorphic f.surjective b (f.connected b) hr
  obtain ⟨A,hA,-⟩ := exists_rootPresentation_tube f.holomorphic f.proper f.connected
    (⟨b,hb⟩ : U) hU hu hs
  exact D.discriminant_ne_zero_of_root_tube (i := i) hb hU hu (fun _ hz ↦ (hsub hz).1.1)
    (fun _ hz ↦ hV (hsub hz).2) hr A hA

end ComplexGeometry.IsEllipticFibration.PeriodData
