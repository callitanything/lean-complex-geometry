module

public import ComplexGeometry.Divisor.NormalBundle.NormalProjection
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Framing the normal line

Dividing a normal projection by a continuous nonzero frame gives a
continuous covector in the ambient cotangent bundle along the immersion.
The preferred chart of the ambient manifold need not vary continuously.
-/

@[expose] public noncomputable section

open Bundle FiberBundle Function IsManifold Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.NormalProjection

variable {E F X M ι : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {i : X → M} {L : LineCocycle F X ι} (P : NormalProjection E i L)
  {s : X → ℂ}

/-- Projection in the frame `s`, expressed as an ambient covector. -/
def covector (s : X → ℂ) (x : X) :
    TangentSpace 𝓘(ℂ,E) (i x) →L[ℂ] Trivial M ℂ (i x) :=
  LinearMap.toContinuousLinearMap ((s x)⁻¹ • P.project x)

theorem covector_ne_zero (hs : ∀ x, s x ≠ 0) (x : X) : P.covector s x ≠ 0 := by
  obtain ⟨v,hv⟩ := P.surjective x 1
  intro h
  have hz : (s x)⁻¹ * P.project x v = 0 := DFunLike.congr_fun h v
  simp [hv,hs x] at hz

theorem ker_covector (hs : ∀ x, s x ≠ 0) (x : X) :
    (P.covector s x).ker = (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x).range := by
  change _ = (modelDifferential F E i x).range
  rw [← P.ker]
  ext v
  change (s x)⁻¹ * P.project x v = 0 ↔ P.project x v = 0
  simp [hs x]

theorem continuous_covector (hi : Continuous i) (hs : ∀ x, s x ≠ 0)
    (hc : ∀ j, ContinuousOn (L.coeff s j) (L.domain j)) :
    Continuous (fun x ↦ TotalSpace.mk' (E →L[ℂ] ℂ)
      (E := fun y ↦ TangentSpace 𝓘(ℂ,E) y →L[ℂ] Trivial M ℂ y) (i x) (P.covector s x)) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  rw [continuousAt_hom_bundle]
  refine ⟨hi.continuousAt, continuousAt_clm_apply.mpr ?_⟩
  intro v
  have ha := (L.domain (L.indexAt a)).isOpen.mem_nhds (L.mem_domain a)
  have hne : L.coeff s (L.indexAt a) a ≠ 0 := by simp [hs a]
  apply ((P.regular a v).continuousAt.div ((hc _).continuousAt ha) hne).congr
  filter_upwards [ha, hi.continuousAt.eventually
    ((chartAt E (i a)).open_source.mem_nhds (mem_chart_source E (i a)))] with x hx hm
  dsimp only [TotalSpace.mk',ContinuousLinearMap.inCoordinates]
  erw [Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_trivializationAt_eq_core hm]
  let z := P.project x (tangentCoordChange 𝓘(ℂ,E) (i a) (i x) (i x) v)
  let c := L.factor (L.indexAt x) (L.indexAt a) x
  have h : c ≠ 0 := L.factor_ne_zero (L.mem_domain x) hx
  change c * z / (c * s x) = (s x)⁻¹ * z
  field_simp [hs x]

end ComplexGeometry.NormalProjection
