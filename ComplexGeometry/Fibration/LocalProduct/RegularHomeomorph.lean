module

import ComplexGeometry.Fibration.RegularValue.RegularTrace
import ComplexGeometry.Topology.FiberBundle.LocalProduct.TubeHomeomorph
import ComplexGeometry.Fibration.LocalProduct.Ehresmann
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Manifold.Chart.ChartCovers
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The homeomorphism type of a regular fiber

Ehresmann's theorem is applied above a second countable chart.
The analytic discriminant gives connectedness of the regular locus.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] [T2Space B]
  {f : X → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap f)

open scoped Topology

variable (hs : Surjective f)

include hf hp hs

/-- Local constancy of the homeomorphism type at an arbitrary regular value. -/
theorem eventually_homeomorphic_fiber {b : B}
    (hb : ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    ∀ᶠ c in 𝓝 b, Nonempty (↥(f ⁻¹' {c}) ≃ₜ ↥(f ⁻¹' {b})) := by
  let := ChartedSpace.locallyCompactSpace F B
  obtain ⟨V,hV,hbV,hct⟩ := exists_secondCountable_open F
    ((mem_regularValueLocus hf hp b).mpr hb)
  let := V.isOpen.locallyCompactSpace
  have hq := contMDiff_tubeProjection hf V
  have hpr := isProperMap_tubeProjection hf.continuous hp V
  have hqs := surjective_tubeProjection hf.continuous hs V
  let := sigmaCompactSpace_of_properMap hpr
  obtain ⟨U,hbU,e,he⟩ := exists_tubeProduct hq hpr hqs
    (fun x ↦ surjective_mfderiv_tubeProjection hf x
      ((mem_regularValueLocus hf hp _).mp (hV x.property) x.val rfl)) (⟨b,hbV⟩ : V)
  have ho : IsOpen ((Subtype.val : V → B) '' U) :=
    V.isOpen.isOpenMap_subtypeVal _ U.isOpen
  filter_upwards [ho.mem_nhds ⟨⟨b,hbV⟩,hbU,rfl⟩] with c hc
  obtain ⟨d,hd,rfl⟩ := hc
  exact ⟨((tubeFiberHomeomorph hf.continuous d).trans
    (fiberHomeomorphOfTubeProduct hq.continuous e he ⟨d,hd⟩)).trans
      (tubeFiberHomeomorph hf.continuous ⟨b,hbV⟩).symm⟩

theorem homeomorphic_regularFibers [PreconnectedSpace B] {b c : B}
    (hb : ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x))
    (hc : ∀ x, f x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    Nonempty (↥(f ⁻¹' {b}) ≃ₜ ↥(f ⁻¹' {c})) := by
  let U := regularValueLocus hf hp
  have hbU : b ∈ U := (mem_regularValueLocus hf hp b).mpr hb
  have hcU : c ∈ U := (mem_regularValueLocus hf hp c).mpr hc
  let : PathConnectedSpace U :=
    (isAnalyticSubset_compl_regularValueLocus hf hp).isAnalyticComplement.pathConnected ⟨b,hbU⟩
  let P : U → Prop := fun y ↦ Nonempty (↥(f ⁻¹' {b}) ≃ₜ ↥(f ⁻¹' {y.val}))
  have h : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    have hy := eventually_homeomorphic_fiber hf hp hs
      ((mem_regularValueLocus hf hp y.val).mp y.property)
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hy] with z hz
    obtain ⟨g⟩ := hz
    exact propext ⟨fun ⟨e⟩ ↦ ⟨e.trans g⟩, fun ⟨e⟩ ↦ ⟨e.trans g.symm⟩⟩
  exact (h.apply_eq_of_preconnectedSpace ⟨b,hbU⟩ ⟨c,hcU⟩).mp ⟨Homeomorph.refl _⟩

end ComplexGeometry
