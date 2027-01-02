module

public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Recognizing an elliptic fibration from one regular fiber
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B}

namespace IsEllipticFibration

theorem genus_eq_one (h : IsEllipticFibration E p) (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e h.holomorphic b hd).genus = 1 := by
  obtain ⟨_,hf⟩ := h.regular_genus
  exact hf b hd

theorem exists_regularFiber_of_equiv (h : IsEllipticFibration E p) (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    ∃ (b : B) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
      IsConnected (p ⁻¹' {b}) ∧ (regularFiberAtlas e h.holomorphic b hd).genus = 1 := by
  obtain ⟨_,b,hd,hc,_⟩ := h.exists_regularFiber
  exact ⟨b,hd,hc,h.genus_eq_one e b hd⟩

theorem off_finite [CompactSpace B] (h : IsEllipticFibration E p) (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    ∃ S : Set B, S.Finite ∧ Dense Sᶜ ∧
      ∀ b ∉ S, ∃ hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x),
        IsConnected (p ⁻¹' {b}) ∧ (regularFiberAtlas e h.holomorphic b hd).genus = 1 := by
  let V := regularValueOpen e h.holomorphic h.proper
  refine ⟨(V : Set B)ᶜ,finite_compl_regularValueOpen_curve h.holomorphic e h.proper,
    by rw [compl_compl]; exact dense_regularValueOpen_curve h.holomorphic e h.proper,?_⟩
  intro b hb
  have hd := (mem_regularValueOpen e h.holomorphic h.proper b).mp (not_not.mp hb)
  exact ⟨hd,h.connected b,h.genus_eq_one e b hd⟩

variable [T2Space X] [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B]

omit [FiniteDimensional ℂ E] in
/-- A proper holomorphic map between preconnected Hausdorff complex manifolds is an elliptic
fibration if it has a connected regular genus-one fiber and a two-dimensional model.
The model, total space, and base are in `Type` as in the regular-fiber genus comparison. -/
theorem of_regularFiber (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
    (d : finrank ℂ E = 2) (c : B)
    (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {c})) (hg : (regularCurveFiberAtlas d hp c hd).genus = 1) :
    IsEllipticFibration E p := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq E (ℂ × ℂ)
    (by simpa [finrank_prod] using d)
  exact ⟨hp,hpr,⟨c⟩,fun b ↦ (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected,
    d,fun b hb ↦ (genus_regularFiber_eq_of_proper hp b hpr e c hd hc hb).trans hg⟩

theorem arithmeticGenus_eq_one (h : IsEllipticFibration E p) (b : B) :
    arithmeticGenus (fiberDivisorSection h.holomorphic b) = 1 := by
  obtain ⟨e,c,hd,hc,hg⟩ := h.exists_regularFiber
  rw [arithmeticGenus_fiber_of_one_regularFiber h.holomorphic b h.proper e c hd hc,hg]
  rfl

end IsEllipticFibration

end ComplexGeometry
