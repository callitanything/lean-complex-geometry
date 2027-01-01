module

public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus

/-!
# Recognizing an elliptic fibration from one regular fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B}

variable [T2Space X] [T2Space B]

namespace IsEllipticFibration

theorem genus_eq_one (h : IsEllipticFibration E p) (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e h.holomorphic b hd).genus = 1 := by
  obtain ⟨f,hf⟩ := h.regular_genus
  rw [← finrank_divisorStructure_regular h.holomorphic b e hd,
    finrank_divisorStructure_regular h.holomorphic b f hd]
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

variable [PreconnectedSpace X] [PreconnectedSpace B]

/-- A proper holomorphic map between preconnected Hausdorff complex manifolds is an elliptic
fibration if it has a connected regular genus-one fiber with the specified model equivalence.
The model, total space, and base are in `Type` as in the regular-fiber genus comparison. -/
theorem of_regularFiber (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
    (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    IsEllipticFibration E p :=
  ⟨hp,hpr,⟨c⟩,fun b ↦ (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected,
    e,fun b hb ↦ (genus_regularFiber_eq_of_proper hp b hpr e c hd hc hb).trans hg⟩

theorem arithmeticGenus_eq_one (h : IsEllipticFibration E p) (b : B) :
    arithmeticGenus (fiberDivisorSection h.holomorphic b) = 1 := by
  obtain ⟨e,c,hd,hc,hg⟩ := h.exists_regularFiber
  rw [arithmeticGenus_fiber_of_one_regularFiber h.holomorphic b h.proper e c hd hc,hg]
  rfl

end IsEllipticFibration

end ComplexGeometry
