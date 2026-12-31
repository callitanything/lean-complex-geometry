module

public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# Elliptic fibrations on complex surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

/-- A proper holomorphic map to a nonempty curve with connected fibers
and smooth general fiber of genus one. Connectedness includes nonemptiness
of the fibers. No section or relative minimality is required. -/
structure IsEllipticFibration (p : X → B) : Prop where
  holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p
  proper : IsProperMap p
  nonempty : Nonempty B
  connected : ∀ b, IsConnected (p ⁻¹' {b})
  regular_genus : ∃ e : E ≃ₗ[ℂ] ℂ × ℂ, ∀ (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
    (regularFiberAtlas e holomorphic b hd).genus = 1

/-- An elliptic compact complex surface in the sense of the fibration
constructed in BHPV VI.5.1. The base is a compact connected smooth curve. -/
def IsEllipticSurface (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] : Prop :=
  IsCompactComplexSurface E X ∧
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsEllipticFibration E p

namespace IsEllipticFibration

variable {E} {p : X → B} (h : IsEllipticFibration E p)

include h

theorem surjective : Surjective p := fun b ↦ (h.connected b).nonempty

theorem dimension : finrank ℂ E = 2 := by
  obtain ⟨e,_⟩ := h.regular_genus
  rw [e.finrank_eq,finrank_prod]
  simp

theorem dense_regularValues :
    Dense {b : B | ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)} :=
  dense_regularValues_curve_of_isClosedMap h.holomorphic h.proper.isClosedMap

theorem finite_criticalValues [CompactSpace B] :
    (p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}).Finite :=
  finite_criticalValues_curve h.holomorphic h.proper.isClosedMap

theorem exists_regularFiber :
    ∃ (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
      (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
      IsConnected (p ⁻¹' {c}) ∧ (regularFiberAtlas e h.holomorphic c hd).genus = 1 := by
  have := h.nonempty
  obtain ⟨e,hg⟩ := h.regular_genus
  obtain ⟨c,hd⟩ := h.dense_regularValues.nonempty
  exact ⟨e,c,hd,h.connected c,hg c hd⟩

end IsEllipticFibration

end ComplexGeometry
