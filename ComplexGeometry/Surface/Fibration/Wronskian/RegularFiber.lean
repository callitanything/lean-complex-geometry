module

import ComplexGeometry.Surface.Fibration.Wronskian.Rank
import ComplexGeometry.Divisor.DefiningSection.TensorRestriction
import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Surface.Fibration.Wronskian.Coordinates

/-!
# A dimension bound after twisting by one regular fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B) (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {b}))

include hr hc in
omit [T1Space B] in
/-- One connected regular fiber suffices. No smoothness of the other
fibers and no global bundle structure are required. -/
theorem finrank_add_fiber_le (d : finrank ℂ E = 2) {ι : Type*} (A : LineCocycle E X ι)
    (hn : Subsingleton A.sections) :
    let L := ((line (point b)).pullback hp).tensor A
    finrank ℂ L.sections ≤ finrank ℂ (L.wronskianLine hp).sections + 1 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  let T := regularFiberAtlas e hp b hr
  let := T.chartedSpace
  let := T.isManifold
  let := isConnected_iff_connectedSpace.mp hc
  let L := ((line (point b)).pullback hp).tensor A
  have hj : Injective (L.pullbackSections T.contMDiff_val) :=
    (isDefiningSection_fiberDivisorSection hp b hr).injective_tensor_restriction
      T.contMDiff_val (fun x hx ↦ ⟨⟨x,hx⟩,rfl⟩) hn
  have := L.finiteDimensional_sections
  have := (L.wronskianLine hp).finiteDimensional_sections
  exact finrank_le_wronskianLine_add_one L hp (finBasisOfFinrankEq ℂ E d)
    T.contMDiff_val (fun x ↦ x.property) (fun x ↦ hr x.val x.property) hj

end ComplexGeometry.LineCocycle
