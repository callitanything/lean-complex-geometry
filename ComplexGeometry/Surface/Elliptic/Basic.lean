module

public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Elliptic.Fibers
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Elliptic fibrations on complex surfaces
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

/-- A proper holomorphic map from a two-dimensional complex manifold to a nonempty curve,
with connected fibers and every regular fiber of genus one. Connectedness includes nonemptiness
of the fibers. The model, total space, and base are in `Type` as in the curve-genus construction.
No section or relative minimality is required. -/
structure IsEllipticFibration (p : X → B) : Prop where
  /-- The map is holomorphic. -/
  holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p
  /-- The map is proper. -/
  proper : IsProperMap p
  /-- The base curve is nonempty. -/
  nonempty : Nonempty B
  /-- Every fiber is nonempty and connected. -/
  connected : ∀ b, IsConnected (p ⁻¹' {b})
  /-- The total-space model has complex dimension two. -/
  dimension : finrank ℂ E = 2
  /-- Every regular fiber has genus one in its dimension-based curve atlas. -/
  regularFiber_genus_eq_one : ∀ (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
    (regularCurveFiberAtlas dimension holomorphic b hd).genus = 1

/-- An elliptic compact complex surface in the sense of the fibration
constructed in BHPV VI.5.1. The base is a compact connected smooth curve. -/
@[expose] def IsEllipticSurface (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] : Prop :=
  IsCompactComplexSurface E X ∧
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsEllipticFibration E p

namespace IsEllipticFibration

variable {E} {p : X → B} (h : IsEllipticFibration E p)

include h

theorem surjective : Surjective p := fun b ↦ (h.connected b).nonempty

theorem dense_regularValues :
    Dense {b : B | ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)} := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ h.dimension
  exact dense_regularValues_curve_of_isClosedMap h.holomorphic h.proper.isClosedMap

theorem finite_criticalValues [CompactSpace B] :
    (p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}).Finite := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ h.dimension
  exact finite_criticalValues_curve h.holomorphic h.proper.isClosedMap

/-- A model splitting for which every regular fiber has genus one. The dimension and genus fields
provide this older formulation. -/
theorem regular_genus [FiniteDimensional ℂ E] :
    ∃ e : E ≃ₗ[ℂ] ℂ × ℂ, ∀ (b : B)
      (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
      (regularFiberAtlas e h.holomorphic b hd).genus = 1 := by
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq E (ℂ × ℂ)
    (by simpa [finrank_prod] using h.dimension)
  exact ⟨e, fun b hd ↦ h.regularFiber_genus_eq_one b hd⟩

theorem exists_regularFiber [FiniteDimensional ℂ E] :
    ∃ (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
      (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
      IsConnected (p ⁻¹' {c}) ∧ (regularFiberAtlas e h.holomorphic c hd).genus = 1 := by
  have := h.nonempty
  obtain ⟨e,hg⟩ := h.regular_genus
  obtain ⟨c,hd⟩ := h.dense_regularValues.nonempty
  exact ⟨e,c,hd,h.connected c,hg c hd⟩

end IsEllipticFibration

end ComplexGeometry
