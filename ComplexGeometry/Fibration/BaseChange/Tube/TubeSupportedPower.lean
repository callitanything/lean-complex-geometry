module

import ComplexGeometry.Fibration.BaseChange.Tube.RootSupportedPower
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import ComplexGeometry.Fibration.Tube.Filling.IrreducibleTubeFiber
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper

/-!
# Canonical powers on the root cover of a tube
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X] [T2Space B]
  (hpr : IsProperMap p) (hc : ∀ a, IsConnected (p ⁻¹' {a}))

omit [T2Space X] in
include hpr hc in
theorem RootPresentation.mem_trivialDegrees_of_tube_section {U : Opens B}
    (b : U) (hU : IsConnected (U : Set B))
    (hu : (U : Set B) ⊆ (chartAt ℂ b.val).source)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))
    (D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b.val (p x.val)))
    (hr : D.IsReduced) {m : ℤ}
    (u : ((canonicalLine E X).power m).sectionsOn (fiberTube hp.continuous U))
    (hs : ∀ y, p y.val ≠ b.val → u.val y ≠ 0) :
    m ∈ trivialDegrees E D.Cover := by
  let : ConnectedSpace (fiberTube hp.continuous U) :=
    connectedSpace_fiberTube hp.continuous hpr hc hU
  let : Nonempty U := ⟨b⟩
  let : Infinite U := infinite_curve U
  let : Nontrivial U := inferInstance
  let q := tubeProjection hp.continuous U
  have hzero : (fun x : fiberTube hp.continuous U ↦ curveParameter b.val (p x.val)) ⁻¹' {0} =
      q ⁻¹' {b} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    have hxU : p x.val ∈ U := x.property
    rw [curveParameter_eq_zero_iff (hu hxU)]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hn : ∃ x, q x ≠ b := by
    obtain ⟨a, ha⟩ := exists_ne b
    obtain ⟨x, hx⟩ := (hc a.val).nonempty
    let x' : fiberTube hp.continuous U := ⟨x, by
      change p x ∈ U
      rw [show p x = a.val from hx]
      exact a.property⟩
    refine ⟨x', ?_⟩
    intro he
    apply ha
    apply Subtype.ext
    exact hx.symm.trans (congrArg Subtype.val he)
  have hZ : IsAnalyticHypersurface E
      ((fun x : fiberTube hp.continuous U ↦ curveParameter b.val (p x.val)) ⁻¹' {0}) := by
    rw [hzero]
    exact isAnalyticHypersurface_fiber (contMDiff_tubeProjection hp U) hn
  have hi' : IsIrreducibleAnalyticSubset E
      ((fun x : fiberTube hp.continuous U ↦ curveParameter b.val (p x.val)) ⁻¹' {0}) := by
    rw [hzero]
    exact hi.tubeProjection b hp.continuous
  let v : ((canonicalLine E (fiberTube hp.continuous U)).power m).sections :=
    ⟨u.val, by
      rw [canonicalLine_sections]
      exact (canonicalLine_sectionsOn E X m (fiberTube hp.continuous U)) ▸ u.property⟩
  have hv : v ≠ 0 := by
    obtain ⟨x, hx⟩ := hn
    intro h
    have hval := congrArg (fun s : ((canonicalLine E (fiberTube hp.continuous U)).power m).sections ↦ s.val x) h
    apply hs x
    · intro he
      apply hx
      apply Subtype.ext
      exact he
    · simpa [v] using hval
  apply D.mem_trivialDegrees_of_supported hr hZ hi' hv
  intro x hx
  by_contra hfx
  have hqne : q x ≠ b := by
    intro he
    apply hfx
    have hb := congrArg Subtype.val he
    change p x.val = b.val at hb
    rw [hb, curveParameter_self]
  apply hs x
  · intro he
    apply hqne
    exact Subtype.ext he
  · exact hx

end ComplexGeometry
